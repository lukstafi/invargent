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

(** A value to which OCaml can give a less general type than the interface does,
    because the export states no type for it or one that OCaml may instantiate. *)
type compared_value = {
  value : string;
  scheme : Terms.typ_scheme;  (** Its type in the interface. *)
  written_in_ocaml : bool;  (** An [external let], the same text in every export. *)
}

(** The variables of toplevel tuples and other compound patterns, and the
    [external let]s, in the order of the program, as far as their types have
    type variables. *)
val compared_values : Terms.annot_item list -> compared_value list

(** The scheme as OCaml can state it: a type variable that an equation fixes is
    replaced by its type. The error says why there is no such scheme, or that the
    equations are too long, since solving them can take exponential space. *)
val promised_type : Terms.typ_scheme -> (Terms.typ_scheme, string) result

(** The file name in an error of [ocamlc] for a text of {!pr_ml_comparing}, by the
    place of the value in {!compared_values}: when the value lacks its promised
    type, and when the signature with that type is itself in error. *)
val comparison_file : [`Value | `Signature] -> int -> string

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
    prints them only when the export does not compile otherwise, or gives a
    value a less general type than the interface does. *)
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

(** The text of one of the printers above, by its options. A signature follows
    each value of {!compared_values} for whose place [compared] gives a type. In
    the signature, an existential type is the datatype that the export declares
    for it. Indices and their constraints are in comments. *)
val pr_ml_comparing :
  compared:(int -> Terms.typ_scheme option) ->
  or_patterns:bool -> bind_types:bool -> name_hidden:bool ->
  funtys:bool -> lettys:bool ->
  Format.formatter -> Terms.annot_item list -> unit
