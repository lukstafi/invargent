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
    [Terms.parser_context], [Terms.all_ex_types], and [Terms.sigma] on both
    normal return and error while keeping [Terms.extype_id] advanced.

    [context] (default none) holds declarations that the interface may use
    without repeating them: those of its program, or of the modules it imports
    (#988). A type, an order element or a lattice constant that the interface
    does not declare is read as the context declares it, wherever the context
    has the declaration. A name that the interface does declare hides the
    context's, and an [order] hides the context's whole order. Nothing of the
    context is among the [items] of the result.

    The context never makes an interface an error that is none by itself. An
    item that only the context's declarations refuse is read without them, and
    {!validate_scheme_in_program} and {!disagreements} judge it on its own. *)
val parse_lexbuf :
  ?file:string -> ?context:Terms.struct_item list -> Lexing.lexbuf -> t

(** Parse a [.gadti] interface from a string. *)
val parse_string : ?file:string -> ?context:Terms.struct_item list -> string -> t

(** Read and parse a [.gadti] interface from a file path. Raises
    [Defs.Report_toplevel] if the file cannot be read or fails to parse. *)
val parse_file : ?context:Terms.struct_item list -> string -> t

(** Pair the entries for a name with its definitions, both in order of
    appearance. Of the longer list, the last ones count, since a later
    definition hides an earlier one. The first component has the entries that
    no definition is left for. *)
val pair_last : 'a list -> 'b list -> 'a list * ('a * 'b) list

(** The refusal of such an entry. The interface has [entries] of them for a
    name, and the program fewer definitions ([sites]). [what] names the kind of
    item. *)
val surplus_message :
  file:string -> program_file:string -> what:string -> string ->
  entries:int -> sites:int -> string

type disagreement = {
  dis_loc : Defs.loc;  (** in the interface *)
  dis_program_loc : Defs.loc option;  (** the program's declaration, if it has one *)
  dis_message : string;  (** names both places, if there are two *)
  dis_repair : string option;
      (** what makes the interface agree, if the program has the declaration *)
}

(** Sort by the position in the interface. *)
val in_file_order : disagreement list -> disagreement list

(** The declarations of the interface that its program lacks or declares
    differently, in the order of the interface. No inference is needed, so a
    caller can tell early which parts of an interface are stale (#990). A
    [val] is not a declaration: it is compared with an inferred type.

    A type has the same keyword and sorts in both files. A [datacons] or an
    [external] has the same types and conditions, node by node as the parser
    gives them, up to the names of variables. It is compared with the program's
    declaration, and with what a written interface has for that one. No solver
    is asked whether two declarations mean the same. An [order] has the same
    elements and relation: its variables range over the listed elements alone. A
    [lattice] is open, so only the relation among the constants that the
    interface names has to be the same.

    [declarations] converts the declarations of a program as the writer of
    interfaces does. It is an argument because it belongs to inference, which
    depends on this library. It is called only if a [datacons] differs from the
    one of the program, and its exceptions are not caught. [source] is the text
    that the interface was parsed from, which messages quote. *)
val disagreements :
  declarations:(Terms.struct_item list -> Terms.annot_item list) ->
  source:string ->
  program_file:string -> program:Terms.struct_item list -> t -> disagreement list

(** The [val]s among [unused] that a new interface of the program gives another
    type. An unused [val] is one that was no contract for its definition, so
    inference did not compare the two. It comes with the place of the definition,
    and with the type that the source gives to the name, if there is one.

    [written] is the new interface, read back from the text [written_source]. A
    [val] keeps its type if it has the one of [written], or the one of the source,
    up to the names of variables and the order of conditions. The comparison is
    node by node, as in {!disagreements}, whose [source] and [program] these are. *)
val changed_vals :
  source:string ->
  program_file:string -> program:Terms.struct_item list ->
  written_source:string -> written:t ->
  t -> (val_entry * Defs.loc * Terms.typ_scheme option) list -> disagreement list

(** Register the existential packages of [entry] in [Terms.all_ex_types] and
    [Terms.sigma] and return its [ve_extypes] in declaration order for
    splicing before the owning definition. *)
val activate_entry : val_entry -> Terms.struct_item list

(** Extract the existential package definitions of [entry] as pure data,
    without mutating [Terms.sigma]. *)
val packages_of_entry :
  val_entry ->
  (Terms.cns_name *
   (Defs.var_name list * Terms.formula * Terms.typ list * Terms.cns_name * Terms.typ list)) list

(** Check that [entry]'s scheme and its existential packages only reference
    type constructors, arities, index sorts, order elements, and active
    lattice constants valid in the target program. [lookup] is from
    {!Terms.index_sorts}, which adds the built-in types to the program's.
    [whole] is as in {!Terms.check_type_sorts}. *)
val validate_scheme_in_program :
  whole:bool ->
  lookup:(Terms.cns_name -> Defs.sort list option) ->
  order:OrderDefs.poset ->
  lattice:LatticeDefs.poset ->
  val_entry ->
  (unit, string) result
