(** The closed-world order sort over {!Sort.S} (#349).

    Satisfiability combines {!OrderClosure} with a finite-domain search over
    the declared poset plus the implicit bottom and top; implication stays
    with closure alone. Abduction runs the joint loop of {!JointAbd} over
    goal-directed candidates.

    One difference from the old search is intended. A derived consequence is
    checked against every maximal universal among its variables, so a tie
    under [Same_quant] or [Same_params] is decided the same way whatever the
    names (#385).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

module Make (P : sig
    (** The declared poset. Called on every use, so it reflects the program
        being solved. *)
    val poset : unit -> OrderDefs.poset
  end) : sig
  include Sort.S with type atom = OrderDefs.atom

  (** Convert a formula whose atoms all have the order sort: boxed order
      atoms and order-sorted [Eqty]. Fails on any other atom. *)
  val of_homogeneous : Terms.formula -> formula

  (** Whether a model of [cnj] exists over [poset]. [~force_search:true]
      skips the lattice shortcut, for comparison with a brute-force oracle. *)
  val has_finite_model :
    ?force_search:bool -> OrderDefs.poset -> formula -> bool

  (** Check one abduction candidate as the joint search does: it implies no
      discarded answer, it is satisfiable, no consequence of its closure has a
      maximal universal outside [bvs], and it keeps every state in
      [verif_cns] and [validation] satisfiable. Returns the extended
      validation states. *)
  val validate_candidate :
    Defs.quant_ops -> bvs:Defs.VarSet.t ->
    ?discard:formula list -> ?verif_cns:state list ->
    ?validation:(Defs.VarSet.t * state) list ->
    formula -> (Defs.VarSet.t * state) list option
end
