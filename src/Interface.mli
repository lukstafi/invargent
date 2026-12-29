(** Reading and validating [.gadti] interface files (#989).

    Designed for reuse by verify/update modes, future module support (#988),
    and update-mode optimizations (#990). Parsing preserves global existential
    registries ([Terms.all_ex_types] and [Terms.sigma]) while advancing
    [Terms.extype_id] so interface package IDs stay disjoint from source
    packages until an entry is explicitly activated. *)

type val_entry = {
  ve_doc : string option;
  ve_name : string;
  ve_kind : Terms.sig_val_kind;
  ve_scheme : Terms.typ_scheme;
  ve_extypes : Terms.struct_item list;
  (** Exact transitive closure of [TypConstr (Extype _)] and
      [ValConstr (Extype _)] items referenced by [ve_scheme], in
      declaration order. *)
  ve_loc : Defs.loc;
}

type t = {
  file : string option;
  items : Terms.struct_item list;
  values : val_entry list;
}

(** Parse a [.gadti] interface from [lexbuf], restoring
    [Defs.current_file_name], [OrderDefs], [LatticeDefs],
    [Terms.all_ex_types], and [Terms.sigma] on both normal return and error
    while keeping [Terms.extype_id] advanced. *)
val parse_lexbuf : ?file:string -> Lexing.lexbuf -> t

(** Parse a [.gadti] interface from a string. *)
val parse_string : ?file:string -> string -> t

(** Read and parse a [.gadti] interface from a file path. Raises
    [Defs.Report_toplevel] if the file cannot be read or fails to parse. *)
val parse_file : string -> t

(** Register the existential packages of [entry] in [Terms.all_ex_types] and
    [Terms.sigma] and return its [ve_extypes] in declaration order for
    splicing before the owning definition. *)
val activate_entry : val_entry -> Terms.struct_item list

(** The items other than the [val] entries and the existential packages of
    their types. *)
val items_beside_vals : t -> Terms.struct_item list

(** Extract the existential package definitions of [entry] as pure data,
    without mutating [Terms.sigma]. *)
val packages_of_entry :
  val_entry ->
  (Terms.cns_name *
   (Defs.var_name list * Terms.formula * Terms.typ list * Terms.cns_name * Terms.typ list)) list

(** Check that [entry]'s scheme and its existential packages only reference
    type constructors, arities, index sorts, order elements, and active
    lattice constants valid in the target program. [whole] is as in
    {!Terms.check_type_sorts}. *)
val validate_scheme_in_program :
  whole:bool ->
  lookup:(Terms.cns_name -> Defs.sort list option) ->
  order:OrderDefs.poset ->
  lattice:LatticeDefs.poset ->
  val_entry ->
  (unit, string) result
