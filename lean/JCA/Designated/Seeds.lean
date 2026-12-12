import JCA.Designated.Repair

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S X : Type} {rank : S → Nat} {n m : Nat}
    (U K : Mask n) (order : Comparison n) [DecidablePred U] [DecidablePred K]
    [DecidableRel order] [DecidableEq S] (a : Tree rank) (Q : Maximal.Tuple rank n X)
    (packing : Packing rank)

attribute [local instance] Decision.termEq member

/-- A binding is a cut of a subtree of the grounded seed. Exclude
    identities and occurs-check failures before assembling systems. -/
def bindings (m : Nat) : Matrix rank n (Fin m) :=
  (slots n m).flatMap fun x =>
    ((Decision.distinct (bodies a Q m)).filter (fun p => decide (x ∉ p.vars))).map
      fun p => Eqn.mk (hole x) p

theorem binding {θ : Var n (Fin m) → Tree rank} (p : Pattern rank (Var n (Fin m)))
    (x) (h : p.eval θ ∈ anchors a Q) (fresh : ¬ occurs x p) :
    Eqn.mk (hole x) p ∈ bindings a Q m := by
  unfold bindings
  exact List.mem_flatMap.mpr ⟨x,slot _,List.mem_map.mpr ⟨p,List.mem_filter.mpr
    ⟨(Decision.mem_distinct ..).mpr (body_mem a Q p h),decide_eq_true
      (fun mem => fresh ((mem_vars ..).mp mem))⟩,rfl⟩⟩

def atoms (mode : Rule) (m : Nat) :=
  if mode = .weak then (bindings a Q m).map (repair U K order packing)
  else bindings a Q m

variable {E : Matrix rank n (Fin m)}

theorem solved_bindings (anchor : Anchored a Q E) (solved : Solved E) :
    E ⊆ bindings a Q m := by
  obtain ⟨θ,sat,hit⟩ := anchor
  intro e mem
  obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp (solved.2 e mem).1
  have l := (head_iff ..).mp h
  have val := sat e mem
  rw [l,eval] at val
  have eq : Eqn.mk (hole x) e.rhs = e := by rw [← l]
  exact eq ▸ binding a Q (θ := θ) e.rhs x (val ▸ hit x) (fun o =>
    (solved.2 e mem).2 x ((mem_vars ..).mpr o) (List.mem_map.mpr ⟨e,mem,h⟩))

/-- Every failing valuation is distinguished by one of the finitely
    many padded primitives. Collect just those which follow from E. -/
theorem weak_bindings (anchor : Anchored a Q E) (weak : Weak U K order E) :
    ∃ F, F ⊆ atoms U K order a Q packing .weak m ∧ Weak U K order F ∧
      ∀ t, Holds F t ↔ Holds E t := by
  classical
  obtain ⟨θ,sat,hit⟩ := anchor
  let use (e : Eqn rank (Var n (Fin m))) :=
    (Scoped U K order e ∨ Valid U [e]) ∧ ∀ t, Holds E t → e.lhs.eval t = e.rhs.eval t
  let F := (atoms U K order a Q packing .weak m).filter (fun e => decide (use e))
  have ok (e) (m : e ∈ F) : use e := of_decide_eq_true (List.mem_filter.mp m).2
  refine ⟨F,fun _ h => (List.mem_filter.mp h).1,fun e h => (ok e h).1,fun t =>
    ⟨?_,fun w e h => (ok e h).2 t w⟩⟩
  intro active e mem
  apply Classical.byContradiction
  intro miss
  obtain ⟨ds,x,p,w,bad⟩ := detect (sat _ mem) miss
  have val := w.force (sat _ mem)
  have b := binding a Q (θ := θ) p x (val ▸ hit x) (w.absent (sat _ mem))
  let f := repair U K order packing (Eqn.mk (hole x) p)
  have candidate : f ∈ atoms U K order a Q packing .weak m := by
    rw [atoms,if_pos rfl]
    exact List.mem_map.mpr ⟨_,b,rfl⟩
  have ready : use f := ⟨repair_weak U K order packing w (weak e mem),
    fun s h => (repair_iff ..).mpr (w.force (h _ mem))⟩
  exact bad ((repair_iff ..).mp (active f (List.mem_filter.mpr ⟨candidate,decide_eq_true ready⟩)))

theorem finite_atoms (mode : Rule) (anchor : Anchored a Q E) (esc : Escape U K order mode E) :
    ∃ F, F ⊆ atoms U K order a Q packing mode m ∧ Escape U K order mode F ∧
      ∀ t, Holds F t ↔ Holds E t := by
  cases mode with
  | weak => exact weak_bindings U K order a Q packing anchor esc
  | strong => exact ⟨E,solved_bindings a Q anchor esc.1,esc,fun _ => Iff.rfl⟩
  | both => exact ⟨E,solved_bindings a Q anchor esc.2.1,esc,fun _ => Iff.rfl⟩

end JCA.Designated.Seed
