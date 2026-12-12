import InvarGenT.Multi.Pin

namespace InvarGenT.Lattice.Multi

abbrev Graph (α : Type) := List (α × α)

variable {α : Type}

def Hits (xs : List α) (g : Graph α) :=
  ∀ e ∈ g, e.1 ∈ xs ∨ e.2 ∈ xs

theorem hits_append (xs : List α) (g h : Graph α) :
    Hits xs (g ++ h) ↔ Hits xs g ∧ Hits xs h := by
  simp only [Hits,List.forall_mem_append]

def cross (xs ys : List α) : Graph α := xs.flatMap fun x => ys.map fun y => (x,y)

theorem hits_cross (pins xs ys : List α) :
    Hits pins (cross xs ys) ↔ (∀ x ∈ xs, x ∈ pins) ∨ ∀ y ∈ ys, y ∈ pins := by
  simp only [Hits,cross,List.forall_mem_flatMap,List.forall_mem_map]
  constructor
  · intro all
    by_cases h : ∀ x ∈ xs, x ∈ pins
    · exact .inl h
    · obtain ⟨x,miss⟩ := Classical.not_forall.mp h
      obtain ⟨m,no⟩ := Classical.not_imp.mp miss
      exact .inr fun y my => (all x m y my).resolve_left no
  · rintro (left | right) x mx y my
    · exact .inl (left x mx)
    · exact .inr (right y my)

namespace Circuit

/-- A pair occurs when its two leaves are separated by a disjunction.
    We permit loops, as in the unsimplified response x ∨ x. -/
def graph : Circuit α → Graph α
  | .bit _ | .lit _ => []
  | .both l r => l.graph ++ r.graph
  | .either l r => l.graph ++ r.graph ++ cross l.support r.support

variable [DecidableEq α]

theorem pin_zero (t : Circuit α) (xs : List α) (a : Bits α) :
    (t.pin xs a).width = 0 ↔ ∀ x ∈ t.support, x ∈ xs := by
  induction t with
  | lit => simp [pin,width,support]
  | bit x => by_cases h : x ∈ xs <;> simp [pin,width,support,h]
  | both l r ih jh =>
    rw [pin,width,support,List.forall_mem_append,← ih,← jh]
    omega
  | either l r ih jh =>
    rw [pin,width,support,List.forall_mem_append,← ih,← jh]
    omega

theorem pin_width (t : Circuit α) (xs : List α) (a : Bits α) :
    (t.pin xs a).width ≤ 1 ↔ Hits xs t.graph := by
  induction t with
  | lit => simp [pin,width,Hits,graph]
  | bit x => by_cases h : x ∈ xs <;> simp [pin,width,h,Hits,graph]
  | both l r ih jh =>
    rw [pin,width,graph,hits_append,← ih,← jh]
    omega
  | either l r ih jh =>
    rw [pin,width,graph,hits_append,hits_append,hits_cross,← ih,← jh,
      ← pin_zero l xs a, ← pin_zero r xs a]
    omega

end Circuit

namespace System

def graph (S : System α) : Graph α := S.rules.flatMap fun r => r.rhs.graph

variable [DecidableEq α]

/-- A vertex cover is exactly a set of cells whose substitution removes
    syntactic branching, before constant propagation. -/
theorem horn_iff_hits (S : System α) (xs : List α) (a : Bits α) :
    (S.pin xs a).horn ↔ Hits xs S.graph := by
  simp only [pin,horn,List.all_eq_true,List.forall_mem_map,decide_eq_true_eq,
    Circuit.pin_width,Hits,graph,List.forall_mem_flatMap]

/-- Cost of trying every assignment of the selected bits, counting
    a full repair tree even when an earlier assignment succeeds. -/
def pinnedVisits (S : System α) (xs pins : List α) :=
  ((Bits.choices pins).map fun a =>
    (S.pin pins a).visits (residual xs pins).length (fun _ => false)).sum

theorem pinned_bound {S : System α} {pins : List α} (cover : Hits pins S.graph)
    (xs : List α) :
    S.pinnedVisits xs pins ≤ 2^pins.length * ((residual xs pins).length + 1) := by
  rw [pinnedVisits,← Bits.choices_length]
  apply sum_budget
  intro a _
  exact horn_visits ((S.horn_iff_hits _ a).mpr cover) _ _

end System
end InvarGenT.Lattice.Multi
