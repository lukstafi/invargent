(** Records (#991).

    A record type is a datatype with one constructor, {!Terms.cns_name.Record},
    which holds the names of the fields. Inference, the checker and the solver
    see an ordinary constructor.

    The parser cannot tell which record a field belongs to, since that can
    depend on a type. It builds the terms below with unresolved names, and
    {!resolve} replaces them when all items are read.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2027
*)

(** The name of a field, and its place in the source. *)
type label = string * Defs.loc

(** {2 Terms with unresolved names}

    Each raises [Report_toplevel] if a field is given twice. *)

(** [{x = e; …}] *)
val construction : (label * Terms.uexpr) list -> Defs.loc -> Terms.uexpr

(** [{r with x = e; …}] *)
val update : Terms.uexpr -> (label * Terms.uexpr) list -> Defs.loc -> Terms.uexpr

(** [r.x] *)
val access : Terms.uexpr -> label -> Defs.loc -> Terms.uexpr

(** [{x = p; …}] *)
val pattern : (label * Terms.pat) list -> Defs.loc -> Terms.pat

(** {2 Resolution} *)

(** Gives each field name its record. If the type of the record is known, the
    type decides. Otherwise the last record declared before, with all the
    fields named, decides. A construction names exactly the fields of its
    record.

    Where types are written, a field name means what it means in OCaml. A type is known
    if it follows from written types, declared constructors, fields and externals, by
    unification in the order of the source. Three things are not known:
    {ul
    {- the type of a function without a written one;}
    {- at an argument, what is expected of the call, and at the record of an update,
       what is expected of the update. OCaml does not know these either;}
    {- in one arm of several, what another arm says.}}
    Packages are transparent here.

    Raises [Report_toplevel] at the field that has no record. *)
val resolve : Terms.struct_item list -> Terms.struct_item list

(** {2 What the program that {!resolve} read last says of its fields} *)

(** Notes for an error at the place, also for one that {!resolve} raised. If the place is
    inside the value or the pattern of a field, a note names the innermost such field and
    gives its declared type. If the place is inside an update, a note gives the kept
    fields whose types depend on the replaced ones. *)
val pr_notes : Format.formatter -> Defs.loc -> unit

(** [misread place record fields] is the reason not to put the pattern of all
    [fields] in the place of the variable, or of the hole for the arms, at [place]:
    {!resolve} would not read it as one of [record]. *)
val misread : Defs.loc -> string -> string list -> string option

(** [check_declaration name vs result phi fields] raises [Report_toplevel] if
    a field is declared twice, or if the result, a field or the constraint uses
    a variable that [vs] does not list. *)
val check_declaration :
  string -> Defs.var_name list -> Terms.typ * Defs.loc -> Terms.formula ->
  (label * Terms.typ) list -> unit
