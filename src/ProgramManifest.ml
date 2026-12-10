(* Read five tab-separated columns of bench/programs.tsv. Skip blank lines
   and column-one '#' comments. Reject any other column count or an empty
   name. Callers receive the name, flags and tags. Tiers and notes are
   opaque here, and callers check duplicate rows. The only tag is "cyclic". *)

let iter_rows ~report table k =
  In_channel.with_open_text table (fun input ->
      In_channel.input_lines input |> List.iteri (fun i line ->
          if String.trim line <> "" && not (String.starts_with ~prefix:"#" line) then
            match String.split_on_char '\t' line with
            | [name; _; flags; tags; _] when name <> "" -> k name flags tags
            | _ ->
              report (Printf.sprintf
                        "line %d must have five tab-separated columns" (i + 1))))

let known_tags = ["cyclic"]

(* The fixture still holds the untranslated OCaml input. *)
let is_untranslated name = name = "liquid_quicksort"

let validate_tags report name raw =
  if raw = "" then Ok []
  else
    let seen = Hashtbl.create 4 in
    let ok = ref true in
    let tags = ref [] in
    List.iter (fun tag ->
        if tag = "" || tag <> String.trim tag then (
          ok := false;
          report (Printf.sprintf "%s: malformed tag list \"%s\"" name raw))
        else if not (List.mem tag known_tags) then (
          ok := false;
          report (Printf.sprintf "%s: unknown tag \"%s\"" name tag))
        else if Hashtbl.mem seen tag then (
          ok := false;
          report (Printf.sprintf "%s: duplicate tag \"%s\"" name tag))
        else (
          Hashtbl.replace seen tag ();
          tags := tag :: !tags))
      (String.split_on_char ',' raw);
    if !ok then Ok (List.rev !tags) else Error ()
