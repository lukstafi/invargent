(** Or-patterns [p1 | p2], which the parser replaces by clauses.

    A pattern of the grammar has a list of alternatives, in the order in which
    OCaml matches them. A source clause becomes one clause for each, so
    inference, the checker and the exports see ordinary clauses. Each copy of
    the clause is marked with its alternative ({!Defs.alternative}).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)

(** The alternatives of a source pattern. Never empty. *)
type t

(** One source clause with an or-pattern stands for at most this many
    clauses, with those inside its copied guards and body. *)
val max_clauses : int

val plain : Terms.pat -> t

(** [p1 | p2]. The locations are those of the two sides.
    @raise Defs.Report_toplevel if they bind different variables. *)
val choice : t * Defs.loc -> t * Defs.loc -> t

(** [p1 as p2], with the location of [p2]. *)
val alias : t -> t * Defs.loc -> Defs.loc -> t
val tuple : t list -> Defs.loc -> t

(** A record pattern, with the name of each field and its location. *)
val record : ((string * Defs.loc) * t) list -> Defs.loc -> t

(** A constructor and the pattern after it. Unless the constructor is
    [unary], a tuple there holds its arguments, in each alternative. *)
val constructor : unary:bool -> string -> t -> Defs.loc -> t

(** The pattern, where a definition or a [fun] needs a single one.
    @raise Defs.Report_toplevel if it has several alternatives, or binds a
    variable twice: then at the second binder (#1531). *)
val single : t -> Defs.loc -> Terms.pat

val has_choice : t -> bool

(** The clauses that a source clause at the location stands for.
    @raise Defs.Report_toplevel at the second binder of a variable that the
    pattern binds twice, or if there are several clauses, and too many, or OCaml
    cannot write one of the patterns ({!Terms.unwritable_pat}). *)
val clauses :
  t -> Terms.uexpr Terms.guard list -> Terms.uexpr -> Defs.loc ->
  (Terms.written_scheme option, unit) Terms.clause list
