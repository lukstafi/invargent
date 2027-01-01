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

    A type is known if it follows from written types, declared constructors,
    fields and externals, without inference. A function without a written type
    has no known type. Packages are transparent here.

    Raises [Report_toplevel] at the field that has no record. *)
val resolve : Terms.struct_item list -> Terms.struct_item list

(** If the place is inside an update of the program that {!resolve} read last,
    says which fields the update keeps whose types depend on the replaced ones. *)
val pr_update_note : Format.formatter -> Defs.loc -> unit

(** [check_declaration name vs result phi fields] raises [Report_toplevel] if
    a field is declared twice, or if the result, a field or the constraint uses
    a variable that [vs] does not list. *)
val check_declaration :
  string -> Defs.var_name list -> Terms.typ * Defs.loc -> Terms.formula ->
  (label * Terms.typ) list -> unit
