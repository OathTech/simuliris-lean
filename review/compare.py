"""Compare an already built Simuliris tree with the Lean port, for human review."""

import argparse
from collections import Counter
from hashlib import md5
import os
from pathlib import Path
import re
import shutil
import subprocess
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


def read_graph(file):
    graph = {}
    for line in file.read_text().splitlines():
        node, *dependencies = line.split()
        if node in graph:
            raise ValueError(f"Duplicate name {node} in {file}")
        graph[node] = set(dependencies)
    if not graph:
        raise ValueError(f"Empty report {file}")
    return graph


def collect(source, modules, tmp):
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
    env["SIMULIRIS_ROCQ_REPORT"] = str(tmp / "rocq")
    env["SIMULIRIS_LEAN_REPORT"] = str(tmp / "lean")
    subprocess.run(["rocq", "compile", "-q", "-Q", str(source / "theories"),
                    "simuliris", "Compare.v"], cwd=tmp, env=env, check=True)
    subprocess.run(["lake", "env", "lean", str(HERE / "LeanDependencies.lean")],
                   cwd=ROOT, env=env, check=True)
    return read_graph(tmp / "rocq"), read_graph(tmp / "lean")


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
            elif line.split(maxsplit=1)[0] in KINDS | {"abbrev"}:
                kind, _, prefix, decl = line.split(maxsplit=3)
                name = ".".join([module, decl] if prefix == "<>" else [module, prefix, decl])
                ordered.setdefault(name, None)  # A local notation may shadow a definition.
                if kind != "abbrev":
                    kinds[name] = kind
        for dep in re.findall(r"^(?:public )?(?:meta )?import (Simuliris\.[\w.]+)$", lean, re.M):
            if dep in names:
                actual.add((module, names[dep]))
        if [n for n in ordered if n in aliases] != [n for n in aliases if n in ordered]:
            print("Check declaration order in", f)
    print(f"{len(files)} modules, {len(imports & actual)}/{len(imports)} internal imports matched")
    for edge in sorted(imports - actual):
        print("Missing import", *edge)
    for edge in sorted(actual - imports):
        print("Extra import", *edge)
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


def compare(rocq, lean, kinds, declared, args):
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
    for n in sorted(kinds.keys() - rocq.keys()):
        print("No retained Rocq constant", n)
    for n in sorted((rocq.keys() & kinds.keys()) - paired):
        print("Unpaired declaration", n)
    if args.show and (args.show not in paired or kinds.get(args.show) not in {"prf", "def", "inst"}):
        raise ValueError(f"No paired proof, definition or instance for {args.show}")
    lemmas = {n for n, k in kinds.items() if k == "prf"}
    for label, categories in [("Proofs", {"prf"}), ("Definitions and instances", {"def", "inst"})]:
        counts = Counter()
        for n in sorted(paired):
            if kinds.get(n) not in categories:
                continue
            a = direct(rocq, n, original, lemmas)
            b = direct(lean, aliases[n], translated, lemmas)
            counts.update(roots=1, matched=len(a & b), source=len(a), extra=len(b - a))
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="built upstream root at 669e5f6")
    parser.add_argument("--show", help="show lemma references for a qualified Rocq name")
    parser.add_argument("--extra", action="store_true", help="list all additional references")
    args = parser.parse_args()
    source = args.source.resolve()
    modules, kinds, declared = inventory(source)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        rocq, lean = collect(source, modules, Path(tmp))
    compare(rocq, lean, kinds, declared, args)


if __name__ == "__main__":
    main()
