"""Compare an already built Simuliris tree with the Lean port, for human review."""

import argparse
from collections import Counter
from hashlib import md5
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
# .glob has entries even for the two aborted proofs and the local Succeed checks.
KINDS = {"prf", "def", "inst", "ind", "constr", "proj", "rec"}
META = """package "dependencies" (
  directory = "."
  requires = "rocq-runtime.vernac"
  plugin(native) = "dependencies.cmxs"
)
"""


def read_report(file, expected):
    graph, bodies, opaque = {}, {}, set()
    for line in file.read_text().splitlines():
        if line.startswith("@"):
            key, tree = line[1:].split("\t", 1)
            if key in bodies:
                raise ValueError(f"Duplicate program {key} in {file}")
            bodies[key] = json.loads(tree)
            continue
        node, *dependencies = line.removeprefix("!").split()
        if line.startswith("!"):
            opaque.add(node)
        if node in graph:
            raise ValueError(f"Duplicate name {node} in {file}")
        graph[node] = set(dependencies)
    if not graph:
        raise ValueError(f"Empty report {file}")
    if bodies.keys() != expected:
        raise ValueError(f"Program inventory mismatch in {file}: {sorted(bodies.keys() ^ expected)}")
    return graph, bodies, opaque


def collect(source, modules, tmp, programs):
    """Compile the query separately, leaving both input trees alone."""
    plugin = tmp / "simuliris_review"
    plugin.mkdir()
    shutil.copyfile(HERE / "dependencies.ml", plugin / "dependencies.ml")
    (plugin / "META").write_text(META)
    subprocess.run(["ocamlfind", "ocamlopt", "-rectypes", "-shared", "-package",
                    "rocq-runtime.vernac", "-o", "dependencies.cmxs", "dependencies.ml"],
                   check=True, cwd=plugin)
    requires = "".join(f"Require {name}.\n" for name in modules)
    (tmp / "Compare.v").write_text(
        requires + 'Declare ML Module "simuliris_review.dependencies".\nSimulirisDependencies.\n')
    env = os.environ.copy()
    env["OCAMLPATH"] = os.pathsep.join(filter(None, [str(tmp), env.get("OCAMLPATH")]))
    env["SIMULIRIS_REVIEW_PROGRAMS"] = " ".join(sorted(programs))
    env["SIMULIRIS_ROCQ_REPORT"] = str(tmp / "rocq")
    env["SIMULIRIS_LEAN_REPORT"] = str(tmp / "lean")
    subprocess.run(["rocq", "compile", "-q", "-Q", str(source / "theories"),
                    "simuliris", "Compare.v"], cwd=tmp, env=env, check=True)
    subprocess.run(["lake", "env", "lean", str(HERE / "LeanDependencies.lean")],
                   cwd=ROOT, env=env, check=True)
    return read_report(tmp / "rocq", programs), read_report(tmp / "lean", programs)


def inventory(source):
    files = re.findall(r"^theories/([\w/]+)\.v$", (source / "_RocqProject").read_text(), re.M)
    modules = {"simuliris." + f.replace("/", "."): f for f in files}
    if not modules or len(modules) != len(files):
        raise ValueError("Empty inventory or duplicate modules in _RocqProject")
    ports = {}
    for path in (ROOT / "Simuliris").rglob("*.lean"):
        if m := re.search(r"^Port of simuliris/theories/([\w/]+)\.v at 669e5f6\.$",
                          path.read_text(), re.M):
            if m[1] in ports:
                raise ValueError(f"Two ports of {m[1]}")
            ports[m[1]] = path
    if set(ports) != set(files):
        raise ValueError(f"Inventory difference {sorted(set(ports) ^ set(files))}")
    names = {".".join(ports[f].relative_to(ROOT).with_suffix("").parts): m
             for m, f in modules.items()}
    kinds, imports, actual, declared = {}, set(), set(), set()
    exports, public = set(), set()
    for module, f in modules.items():
        glob = (source / "theories" / (f + ".glob")).read_text().splitlines()
        data = (source / "theories" / (f + ".v")).read_bytes()
        digest = md5(data, usedforsecurity=False).hexdigest()
        if glob[:2] != [f"DIGEST {digest}", f"F{module}"]:
            raise ValueError(f"Wrong or stale .glob for {module}")
        lean = ports[f].read_text()
        aliases = re.findall(r"rocq_alias\s+([^\s\],]+)", lean.replace("«", "").replace("»", ""))
        for alias in aliases:
            if not alias.startswith(module + ".") or alias in declared:
                raise ValueError(f"Misplaced or duplicate alias in {f}: {alias}")
            declared.add(alias)
        ordered = {}
        for line in glob[2:]:
            if not line.strip():
                continue
            if line.startswith("R") and line.endswith(" lib"):
                dep = line.split()[1]
                if dep.startswith("simuliris."):
                    imports.add((module, dep))
                    # A .glob library entry points at the module name, possibly
                    # on a continuation line of the pinned Require command.
                    offset = int(line[1:line.index(":")])
                    _, keyword, mode = data[:offset].rpartition(b"Require")
                    if not keyword or b".\n" in mode:
                        raise ValueError(f"Cannot locate Require for {module} -> {dep}")
                    if re.match(rb"\s+Export\b", mode):
                        exports.add((module, dep))
            elif line.split(maxsplit=1)[0] in KINDS | {"abbrev"}:
                kind, _, prefix, decl = line.split(maxsplit=3)
                name = ".".join([module, decl] if prefix == "<>" else [module, prefix, decl])
                ordered.setdefault(name, None)  # A local notation may shadow a definition.
                if kind != "abbrev":
                    kinds[name] = kind
        for pub, dep in re.findall(r"^(public )?(?:meta )?import (Simuliris\.[\w.]+)$", lean, re.M):
            if dep in names:
                actual.add((module, names[dep]))
                if pub:
                    public.add((module, names[dep]))
        if [n for n in ordered if n in aliases] != [n for n in aliases if n in ordered]:
            print("Check declaration order in", f)
    print(f"{len(files)} modules, {len(imports & actual)}/{len(imports)} internal imports matched")
    for edge in sorted(imports - actual):
        print("Missing import", *edge)
    for edge in sorted(actual - imports):
        print("Extra import", *edge)
    print(f"Rocq exports, {len(exports & public)}/{len(exports)} public in Lean")
    for edge in sorted(exports - public):
        print("Missing public import", *edge)
    return modules, kinds, declared


def direct(graph, root, names, lemmas):
    """Stop at every paired declaration. Traverse only unpaired helpers."""
    seen, result = set(), set()
    todo = list(graph[root])
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        if n in names:
            if names[n] in lemmas:
                result.add(names[n])
        else:
            todo.extend(graph[n])
    return result


def program_names(kinds):
    """At the pin these are the example bodies and one scalar size constant."""
    return {n for n, k in kinds.items() if k == "def" and (
        (".examples." in n and not n.endswith(".val_rel")) or
        n.startswith("simuliris.tree_borrows.read_read_reorder.read_reorder."))}


def program(term, names):
    """Translate library representations, keeping every Simuliris application."""
    def child(t):
        return program(t, names)

    if type(term) is int:
        return term
    if type(term) is str:
        if term in names:
            return names[term]
        if re.fullmatch(r"#[1-9][0-9]*", term):
            return term
        atoms = {
            "Corelib.Init.Datatypes.true": "true", "Bool.true": "true",
            "Corelib.Init.Datatypes.false": "false", "Bool.false": "false",
            "Corelib.Numbers.BinNums.xH": 1, "Corelib.Init.Datatypes.O": 0,
            "Corelib.Numbers.BinNums.Z0": 0, "Stdlib.Strings.String.EmptyString": b"",
            "stdpp.binders.BAnon": "anonymous", "Simuliris.Binder.anon": "anonymous",
        }
        return atoms[term]
    head, *args = term
    if head in names or (head, len(args)) in (("let", 2), ("fun", 1)):
        return (names.get(head, head), *map(child, args))
    if head in ("stdpp.binders.BNamed", "Simuliris.Binder.named") and len(args) == 1:
        return ("binder", child(args[0]))
    if head == "Simuliris.Ident.ofString" and len(args) == 1 and args[0][0] == "string":
        return args[0][1].encode("utf-8")
    if head == "Stdlib.Strings.String.String" and len(args) == 2:
        return child(args[0]) + child(args[1])
    if head == "Stdlib.Strings.Ascii.Ascii" and len(args) == 8:
        bits = [{"true": 1, "false": 0}[child(arg)] for arg in args]
        return bytes([sum(bit << i for i, bit in enumerate(bits))])
    if head == "OfNat.ofNat":
        _, n, inst = args
        if inst in (["instOfNat", n], ["instOfNatNat", n]):
            return child(n)
    if head in ("Stdlib.ZArith.BinInt.Z.of_nat", "Corelib.Numbers.BinNums.Zpos") and len(args) == 1:
        return child(args[0])
    if head == "Corelib.Init.Datatypes.S" and len(args) == 1:
        return child(args[0]) + 1
    if head in ("Corelib.Numbers.BinNums.xI", "Corelib.Numbers.BinNums.xO") and len(args) == 1:
        return 2 * child(args[0]) + int(head.endswith("xI"))
    if head in ("Corelib.Init.Datatypes.pair", "Prod.mk") and len(args) == 4:
        return ("pair", *map(child, args[-2:]))
    if head in ("Corelib.Init.Datatypes.nil", "List.nil") and len(args) == 1:
        return ("nil",)
    if head in ("Corelib.Init.Datatypes.cons", "List.cons") and len(args) == 3:
        return ("cons", *map(child, args[-2:]))
    if head == "EmptyCollection.emptyCollection" and len(args) == 2:
        return ()
    if head == "stdpp.base.singletonM" and len(args) == 6:
        return ("insert", (), *map(child, args[-2:]))
    if head == "stdpp.base.insert" and len(args) == 7:
        return ("insert", child(args[-1]), *map(child, args[-3:-1]))
    if head == "Std.ExtTreeMap.insert" and len(args) == 7:
        return ("insert", *map(child, args[-3:]))
    raise ValueError(f"Unhandled program application {head}")


def compare_programs(rocq, lean, original, translated, show):
    matches = 0
    for n in sorted(rocq):
        a, b = program(rocq[n], original), program(lean[n], translated)
        if a == b:
            matches += 1
        else:
            print("Different program body", n)
        if n == show:
            print("  Rocq", a)
            print("  Lean", b)
    print(f"Example definitions, {matches}/{len(rocq)} bodies matched")


def compare(source, port, kinds, declared, args):
    rocq, rocq_bodies, rocq_opaque = source
    lean, lean_bodies, lean_opaque = port
    aliases = {}
    for n, body in lean.items():
        if n.startswith("Rocq.simuliris."):
            if len(body) != 1:
                raise ValueError(f"Expected one target for {n}, got {body}")
            target, = body
            if target not in lean:
                raise ValueError(f"Missing Lean target for {n}")
            aliases[n.removeprefix("Rocq.")] = target
    if declared != aliases.keys():
        raise ValueError(f"Source and compiled aliases differ: {sorted(declared ^ aliases.keys())}")
    paired = rocq.keys() & aliases.keys()
    original = {n: n for n in paired}
    translated = {aliases[n]: n for n in paired}
    if not paired or len(paired) != len(translated):
        raise ValueError("Missing or ambiguous alias mapping")
    print(f"{len(paired)} paired constants, {len(aliases)} aliases including syntax and tactics")
    for name in sorted(paired):
        if aliases[name].startswith("_private."):
            print("Private Lean target", name, "=>", aliases[name])
    opaque = paired & rocq_opaque
    exposed = {n for n in opaque if aliases[n] not in lean_opaque}
    print(f"Opaque Rocq bodies, {len(opaque - exposed)}/{len(opaque)} remain opaque in Lean")
    for n in sorted(exposed):
        print("Exposed body", n, "=>", aliases[n])
    for n in sorted(kinds.keys() - rocq.keys()):
        print("No retained Rocq constant", n)
    for n in sorted((rocq.keys() & kinds.keys()) - paired):
        print("Unpaired declaration", n)
    if args.show is not None and (
        args.show not in paired or kinds.get(args.show) not in {"prf", "def", "inst"}
    ):
        raise ValueError(f"No paired proof, definition or instance for {args.show}")
    if args.programs:
        compare_programs(rocq_bodies, lean_bodies, original, translated, args.show)
    lemmas = {n for n, k in kinds.items() if k == "prf"}
    for label, categories in [("Proofs", {"prf"}), ("Definitions and instances", {"def", "inst"})]:
        counts = Counter()
        for n in sorted(paired):
            if kinds.get(n) not in categories:
                continue
            a = direct(rocq, n, original, lemmas)
            b = direct(lean, aliases[n], translated, lemmas)
            counts.update(roots=1, matched=len(a & b), source=len(a), extra=len(b - a))
            # Keep totals global. Only the per-caller detail is scoped by --show.
            if args.show is not None and n != args.show and not args.extra:
                continue
            if n == args.show:
                print(n, "=>", aliases[n])
                for dep in sorted(a & b):
                    print("  Both", dep, "=>", aliases[dep])
            for dep in sorted(a - b):
                print("Missing use", n, "->", dep)
            if args.extra or args.show == n:
                for dep in sorted(b - a):
                    print("Extra use", n, "->", dep)
        print(f"{label} ({counts['roots']}), {counts['matched']}/{counts['source']} "
              f"lemma references matched, {counts['extra']} extra")
    return translated.keys()


def audit(roots, tmp):
    """Ask Lean about dependencies of every paired declaration, including imports."""
    file = tmp / "roots"
    file.write_text("\n".join(sorted(roots)) + "\n")
    sys.stdout.flush()
    env = dict(os.environ, SIMULIRIS_REVIEW_ROOTS=str(file))
    subprocess.run(["lake", "env", "lean", str(HERE / "Trust.lean")],
                   cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="built upstream root at 669e5f6")
    parser.add_argument("--show", help="show lemma references for a qualified Rocq name")
    parser.add_argument("--extra", action="store_true", help="list all additional references")
    parser.add_argument("--programs", action="store_true", help="compare example program bodies")
    parser.add_argument("--trust", action="store_true", help="list axioms and runtime annotations")
    args = parser.parse_args()
    source = args.source.resolve()
    modules, kinds, declared = inventory(source)
    programs = program_names(kinds) if args.programs else set()
    if args.programs and not programs:
        raise ValueError("No example definitions found")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        rocq, lean = collect(source, modules, Path(tmp), programs)
        roots = compare(rocq, lean, kinds, declared, args)
        if args.trust:
            audit(roots, Path(tmp))


if __name__ == "__main__":
    main()
