import JCA.RationalSearch.Read

/- For completeness, compress an arbitrary model to one state per
   written subterm value. A spare state accommodates unused variables.
   Only the explicitly built constructors have to survive compression. -/
namespace JCA.RationalSearch
variable {S V : Type} {rank : S → Nat}

structure Sample (rank : S → Nat) (V : Type) where
  written : List (Pattern rank V)
  closed : ∀ {g} {a : Fin (rank g) → Pattern rank V}, .node g a ∈ written →
    ∀ i, a i ∈ written

namespace Sample
variable (W : Sample rank V) (θ : V → Rational.Tree rank)

def width := W.written.length + 1
abbrev State := Fin W.width
def values := W.written.map (Rational.eval θ)

theorem marked {p : Pattern rank V} (m : p ∈ W.written) :
    Rational.eval θ p ∈ W.values θ := List.mem_map.mpr ⟨p,m,rfl⟩

noncomputable def code (t : Rational.Tree rank) : W.State := by
  classical
  exact ⟨(W.values θ).idxOf t,by
    by_cases m : t ∈ W.values θ
    · have h := List.idxOf_lt_length m
      simp only [values,List.length_map] at h
      exact Nat.lt_succ_of_lt h
    · rw [List.idxOf_eq_length m,values,List.length_map]
      exact Nat.lt_succ_self _⟩

theorem inject {t u : Rational.Tree rank} (mt : t ∈ W.values θ)
    (mu : u ∈ W.values θ) (eq : W.code θ t = W.code θ u) : t = u := by
  classical
  have a := recover mt
  have b := recover mu
  have he : (W.values θ).idxOf t = (W.values θ).idxOf u := congrArg Fin.val eq
  exact a.symm.trans ((congrArg (W.values θ).get (Fin.ext he)).trans b)

def Built (i : W.State) :=
  ∃ (f : S) (args : Fin (rank f) → Pattern rank V),
    .node f args ∈ W.written ∧ W.code θ (Rational.eval θ (.node f args)) = i

/-- For a state with no written constructor, choose an arbitrary root
    and make every child a loop back to the same state. -/
noncomputable def graph (β : W.State → S) : Graph rank W.width := by
  classical
  exact fun i => if h : W.Built θ i then
    ⟨h.choose,fun j => W.code θ (Rational.eval θ (h.choose_spec.choose j))⟩
  else ⟨β i,fun _ => i⟩

theorem free (β : W.State → S) (i : W.State) (h : ¬ W.Built θ i) :
    (W.graph θ β i).1 = β i := by rw [graph,dif_neg h]

theorem fixed (β : W.State → S) {f : S} {args : Fin (rank f) → Pattern rank V}
    (m : .node f args ∈ W.written) :
    W.graph θ β (W.code θ (Rational.eval θ (.node f args))) =
      ⟨f,fun j => W.code θ (Rational.eval θ (args j))⟩ := by
  let i := W.code θ (Rational.eval θ (.node f args))
  have h : W.Built θ i := ⟨f,args,m,rfl⟩
  rw [graph,dif_pos h]
  suffices ∀ (g : S) (bs : Fin (rank g) → Pattern rank V),
      .node g bs ∈ W.written ∧ W.code θ (Rational.eval θ (.node g bs)) = i →
      (⟨g,fun j => W.code θ (Rational.eval θ (bs j))⟩ : Layer rank W.width) =
      ⟨f,fun j => W.code θ (Rational.eval θ (args j))⟩ from
    this _ _ h.choose_spec.choose_spec
  rintro g bs ⟨mb,eq⟩
  have same := W.inject θ (W.marked θ mb) (W.marked θ m) eq
  obtain rfl := (Rational.Tree.node.inj same).1
  have children := eq_of_heq (Rational.Tree.node.inj same).2
  exact congrArg (Sigma.mk _) (funext fun j => congrArg (W.code θ) (congrFun children j))

noncomputable def valuation := W.code θ ∘ θ

variable [DecidableEq S]

theorem read_code (β : W.State → S) (p : Pattern rank V) (m : p ∈ W.written) :
    read (W.graph θ β) (W.valuation θ) (W.code θ (Rational.eval θ p)) p = true := by
  induction p with
  | hole x => exact decide_eq_true rfl
  | node f args ih =>
    apply (read_node ..).mpr
    exact ⟨_,W.fixed θ β m,fun j => ih j (W.closed m j)⟩

end Sample
end JCA.RationalSearch
