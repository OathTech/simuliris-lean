(* Released under the BSD 3-Clause license as described in LICENSE.
   Rocq 9.3 query for compare.py. Only body references to constants can
   lead to lemmas. Inductives and constructors are leaves in this graph. *)

open Names
module Nameset = Set.Make (String)
let local_name = String.starts_with ~prefix:"simuliris."

let rec collect acc t =
  match Constr.kind t with
  | Constr.Const (c, _) ->
    let name = Constant.to_string c in
    if local_name name then Nameset.add name acc else acc
  | _ -> Constr.fold collect acc t

let inspect ~opaque_access =
  let env = Global.env () in
  Out_channel.with_open_text (Sys.getenv "SIMULIRIS_ROCQ_REPORT") (fun out ->
    Environ.fold_constants (fun c body () ->
      let name = Constant.to_string c in
      if local_name name then begin
        let used = match Global.body_of_constant_body opaque_access body with
          | Some (t, _, _) -> collect Nameset.empty t
          | None -> failwith ("No body for " ^ name)
        in
        Printf.fprintf out "%s\n" (String.concat " " (name :: Nameset.elements used))
      end) env ();
    Environ.fold_inductives (fun c body () ->
      let name = MutInd.to_string c in
      if local_name name then begin
        let prefix = String.sub name 0 (String.rindex name '.' + 1) in
        let emit id = Printf.fprintf out "%s%s\n" prefix (Id.to_string id) in
        Array.iter (fun packet ->
          emit packet.Declarations.mind_typename;
          Array.iter emit packet.Declarations.mind_consnames)
          body.Declarations.mind_packets
      end) env ())

let () =
  let open Vernacextend in
  static_vernac_extend ~plugin:(Some "simuliris_review.dependencies")
    ~command:"SimulirisDependencies" ~classifier:(fun ~atts:_ _ -> classify_as_query)
    ~ignore_kw:false ?entry:None
    [TyML (false, TyTerminal ("SimulirisDependencies", TyNil),
           (fun ?loc:_ ~atts () ->
             Attributes.unsupported_attributes atts;
             Vernactypes.vtopaqueaccess inspect), None)]
