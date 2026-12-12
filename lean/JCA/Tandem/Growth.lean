import JCA.Tandem.Size
import JCA.Direct.Doubling

namespace JCA.Tandem.Growth
open Words Pattern
variable {S H : Type} {rank : S → Nat} {n : Nat}

theorem next_nodes (a : Letter rank) (t : Tree rank) :
    (next a t).nodes = t.nodes+1 := by
  have one (k : Nat) (h : k = 1) : (List.ofFn fun _ : Fin k => t.nodes).sum = t.nodes := by
    subst k; rfl
  rw [next,Tree.nodes,one _ a.property]

theorem nodes (w : List (Letter rank)) (t : Tree rank) :
    (applyWord w t).nodes = t.nodes+w.length := by
  induction w <;> simp [applyWord,next_nodes, *, Nat.add_assoc]

/-- The effect of changing some of the parameters of a monadic term
    is either zero or the exact change at its only variable leaf. -/
theorem effect (mono : Monadic.Mono rank) (u : Pattern rank H) (θ ρ : H → Tree rank) :
    (u.eval θ = u.eval ρ ∧ ∀ x, ¬ occurs x u) ∨
      ∃ x, occurs x u ∧ (u.eval θ).nodes + (ρ x).nodes = (u.eval ρ).nodes + (θ x).nodes := by
  by_cases free : ∃ x, occurs x u
  · obtain ⟨x,h⟩ := free
    refine .inr ⟨x,h,?_⟩
    obtain ⟨w,rfl⟩ := chain mono h
    simp only [eval_spell,Pattern.eval,nodes]
    omega
  · exact .inl ⟨congr_eval _ fun x h => (free ⟨x,h⟩).elim,fun x h => free ⟨x,h⟩⟩

variable (s : Signature rank)

/-- In a probe, input j grows by dⱼ letters. The required increase
    between the two sides at slot i lies in the same positive band. -/
structure Probe (p : Fin n → H) (Z Y : Fin n → Pattern rank H) (d : Fin n → Nat) : Prop where
  pos : ∀ i, 0 < d i
  band : ∀ i j k, d i < d j + d k
  low : ∃ θ, (∀ i, θ (p i) = s.base) ∧ ∀ i, (Y i).eval θ = (Z i).eval θ
  high : ∀ ρ, (∀ i, ρ (p i) = applyWord (List.replicate (d i) s.g) s.base) →
    ∀ i, ((Y i).eval ρ).nodes = ((Z i).eval ρ).nodes + d i
  ready : ∃ ρ : H → Tree rank, ∀ i, ρ (p i) = applyWord (List.replicate (d i) s.g) s.base

namespace Probe
variable {s : Signature rank} {p : Fin n → H} {Z Y : Fin n → Pattern rank H} {d : Fin n → Nat}
    (test : Probe s p Z Y d) (mono : Monadic.Mono rank)
include test mono

theorem read (i : Fin n) :
    ∃ j w, d i = d j ∧ Y i = spell w (.hole (p j)) ∧ Z i = lift (applyWord w s.base) := by
  classical
  obtain ⟨θ,small,same⟩ := test.low
  obtain ⟨φ,large⟩ := test.ready
  let ρ (x : H) := if ∃ j, x = p j then φ x else θ x
  have top (j) : ρ (p j) = applyWord (List.replicate (d j) s.g) s.base := by
    rw [show ρ (p j) = φ (p j) from if_pos ⟨j,rfl⟩,large]
  have diff (u : Pattern rank H) :
      (u.eval ρ).nodes = (u.eval θ).nodes ∨
      ∃ j, occurs (p j) u ∧ (u.eval ρ).nodes = (u.eval θ).nodes + d j := by
    rcases effect mono u θ ρ with ⟨e,_⟩ | ⟨x,h,eq⟩
    · exact .inl (congrArg Tree.nodes e.symm)
    by_cases m : ∃ j, x = p j
    · obtain ⟨j,rfl⟩ := m
      rw [top,nodes,List.length_replicate,small] at eq
      exact .inr ⟨j,h,by omega⟩
    · rw [show ρ x = θ x from if_neg m] at eq
      exact .inl (by omega)
  have eq := test.high ρ top i
  have old := congrArg Tree.nodes (same i)
  have := test.pos i
  obtain ⟨j,hit,dy⟩ := (diff (Y i)).resolve_left (by
    rcases diff (Z i) with e | ⟨_,_,e⟩ <;> omega)
  have dz := (diff (Z i)).resolve_right (by
    rintro ⟨k,_,e⟩
    have := test.band j i k
    omega)
  have equal : d i = d j := by omega
  obtain ⟨w,y⟩ := chain mono hit
  have z (x) : ¬ occurs x (Z i) := by
    intro occ
    obtain ⟨u,a⟩ := chain mono occ
    have outside : ¬∃ k, x = p k := by
      rintro ⟨k,rfl⟩
      simp only [a,eval_spell,Pattern.eval,top,small,nodes,List.length_replicate] at dz
      have := test.pos k
      omega
    let ψ (b) := if b = x then next s.g (ρ b) else ρ b
    have bigger := test.high ψ (fun k => by
      rw [show ψ (p k) = ρ (p k) from if_neg (fun e : p k = x => outside ⟨k,e.symm⟩),top]) i
    have yes : ψ x = next s.g (ρ x) := if_pos rfl
    have no : ψ (p j) = ρ (p j) := if_neg (fun e : p j = x => outside ⟨j,e.symm⟩)
    simp only [y,a,eval_spell,Pattern.eval,yes,no,nodes,next_nodes] at bigger eq
    omega
  refine ⟨j,w,equal,y,?_⟩
  apply Pattern.separate (alphabet s)
  intro σ
  rw [congr_eval (θ := σ) (φ := θ) (Z i) (fun x h => (z x h).elim),
    ← same,y,eval_spell,Pattern.eval,small,eval_lift]

end Probe
end JCA.Tandem.Growth
