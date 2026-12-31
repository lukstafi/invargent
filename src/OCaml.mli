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

(** An or-pattern stays one where OCaml is known to give its alternatives the
    meaning and the types that clauses of their own have. Elsewhere each
    alternative is a clause.
    @raise Defs.Report_toplevel if the program has a hole, or a pattern that
    OCaml cannot write ({!Terms.unwritable_pat}) in a clause that is not dropped. *)
val pr_ml :
  funtys:bool -> lettys:bool ->
  Format.formatter -> Terms.annot_item list -> unit

(** Like {!pr_ml}, and also binds the type variables of a tuple or another
    compound pattern around its value, and annotates each function whose type
    OCaml does not already know. OCaml seldom needs these types, so the driver
    prints them only when the export does not compile otherwise. *)
val pr_ml_binding_types :
  funtys:bool -> lettys:bool ->
  Format.formatter -> Terms.annot_item list -> unit

(** Like {!pr_ml_binding_types}, and also prints what the constraint tells of a
    type that inference left unknown. Where the type of a function mentions one
    that a constructor hides, the constructor's pattern gives the hidden type a
    name. The driver tries this last, so an export that compiles without the
    names keeps its text. *)
val pr_ml_naming_types :
  funtys:bool -> lettys:bool ->
  Format.formatter -> Terms.annot_item list -> unit

(** Like {!pr_ml}, with a clause for every alternative. With [bind_types] it is
    like {!pr_ml_binding_types}, and with [name_hidden] as well, like
    {!pr_ml_naming_types}. The driver prints it if an export that has
    or-patterns does not compile. *)
val pr_ml_without_or_patterns :
  bind_types:bool -> name_hidden:bool -> funtys:bool -> lettys:bool ->
  Format.formatter -> Terms.annot_item list -> unit
