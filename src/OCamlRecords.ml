(* Which record OCaml takes each field from, for [RecordTest].

   Usage: OCamlRecords.exe FILE
   FILE holds OCaml programs, with a zero byte between two. Each is typed as by
   [ocamlc -principal -nopervasives]. The output has a line for each program: [refused],
   or [accepted] and a [START-END:RECORD] for each record expression and pattern, and for
   the record of each access. The places are offsets in the program. *)
open Typedtree

let record loc (label : Data_types.label_description) =
  Printf.sprintf "%d-%d:%s" loc.Location.loc_start.pos_cnum loc.loc_end.pos_cnum
    (Path.name (Data_types.lbl_res_type_path label))

let records structure =
  let found = ref [] in
  let add loc label = found := record loc label :: !found in
  let expr iterator e =
    (match e.exp_desc with
     | Texp_record { fields; _ } -> add e.exp_loc (fst fields.(0))
     | Texp_field (r, _, label) -> add r.exp_loc label
     | _ -> ());
    Tast_iterator.default_iterator.expr iterator e in
  let pat (type k) iterator (p : k general_pattern) =
    (match p.pat_desc with
     | Tpat_record ((_, label, _) :: _, _) -> add p.pat_loc label
     | _ -> ());
    Tast_iterator.default_iterator.pat iterator p in
  let iterator = { Tast_iterator.default_iterator with expr; pat } in
  iterator.structure iterator structure;
  List.rev !found

let () =
  Clflags.principal := true;
  Clflags.nopervasives := true;
  ignore (Warnings.parse_options false "-a");
  Compmisc.init_path ();
  List.iter (fun source ->
      match
        let parsed = Parse.implementation (Lexing.from_string source) in
        let structure, _, _, _, _ = Typemod.type_structure (Compmisc.initial_env ()) parsed in
        structure
      with
      | structure -> print_endline (String.concat " " ("accepted" :: records structure))
      | exception exn ->
        (match Location.error_of_exn exn with
         | Some (`Ok _) -> print_endline "refused"
         | _ -> raise exn))
    (String.split_on_char '\000' (In_channel.with_open_bin Sys.argv.(1) In_channel.input_all))
