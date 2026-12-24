(** Generating OCaml source ([.ml]) for InvarGenT. Interface ([.gadti])
    printing lives in {!Terms.pr_signature}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013
    @author Lukasz Stafiniak lukstafi (AT) gmail.com
    @since Mar 2013
*)

(** Drop [assert false] clauses from exported code. Clearing this flag
    with [-keep_assert_false] also delays negative guards by one search pass,
    retrying the earlier schedule on a reachable-assertion refusal. *)
val drop_assert_false : bool ref

val pr_ml :
  funtys:bool -> lettys:bool ->
  Format.formatter -> Terms.annot_item list -> unit
