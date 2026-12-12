import JCA.Groups.Counting
import JCA.Tandem.Growth

namespace JCA.Groups
open Words Pattern Monadic
variable {S H : Type} {rank : S → Nat} {n : Nat}

abbrev Ports (n : Nat) (X : Type) := (i : Fin n) → Port i → X

def signal (s : Signature rank) (i : Fin n) :=
  applyWord (List.replicate (i.val+1) s.g) s.base

/-- The test needs no separation between the principal port and
    another port in its group. Only the additional ports must differ. -/
structure Tests (s : Signature rank) (p : Ports n H) (Z : Fin n → Pattern rank H)
    (Y : Ports n (Pattern rank H)) : Prop where
  distinct : ∀ i (j k : Fin (width i)), p i j.succ = p i k.succ → j = k
  sat : ∃ θ, ∀ i j, (Y i j).eval θ = (Z i).eval θ
  pin : ∀ θ, (∀ i j, (Y i j).eval θ = (Z i).eval θ) → ∀ i j, θ (p i j) = s.base
  high : ∃ φ : H → Tree rank, ∀ i j, φ (p i j) = signal s i
  agree : ∀ φ, (∀ i j, φ (p i j) = signal s i) →
    ∀ i j, (Y i j).eval φ = (Y i 0).eval φ

namespace Tests
variable {s : Signature rank} {p : Ports n H} {Z : Fin n → Pattern rank H}
    {Y : Ports n (Pattern rank H)} (t : Tests s p Z Y)
include t

theorem seen (i) (j : Port i) :
    (∃ x, occurs (p i j) (Z x)) ∨ ∃ x u, occurs (p i j) (Y x u) := by
  classical
  obtain ⟨θ,h⟩ := t.sat
  apply Classical.byContradiction
  intro miss
  let ρ (a) := if a = p i j then s.tip else θ a
  have keep (v : Pattern rank H) (no : ¬ occurs (p i j) v) : v.eval ρ = v.eval θ :=
    congr_eval v fun a reads => if_neg (show a ≠ p i j from fun eq => no (eq ▸ reads))
  have bad := t.pin ρ (fun x u => by
    rw [keep (Y x u) (fun m => miss (.inr ⟨x,u,m⟩)),h,
      keep (Z x) (fun m => miss (.inl ⟨x,m⟩))]) i j
  exact s.distinct (by simpa [ρ] using bad.symm)

variable (mono : Mono rank)
include mono

open Tandem.Growth in
theorem assigned : ∀ i (j : Port i), ∃ k, occurs (p i k) (Y i j) := by
  classical
  obtain ⟨θ,h⟩ := t.sat
  obtain ⟨φ,high⟩ := t.high
  let ρ (x : H) := if ∃ i u, p i u = x then φ x else θ x
  have set (i) (u : Port i) : ρ (p i u) = signal s i :=
    (show ρ (p i u) = φ (p i u) from if_pos ⟨i,u,rfl⟩).trans (high i u)
  let colour (i) := ((Y i 0).eval ρ).nodes - ((Z i).eval θ).nodes
  have diff (i) (j : Port i) :
      colour i = ((Y i j).eval ρ).nodes - ((Y i j).eval θ).nodes := by
    rw [t.agree ρ set,h]
  have takes (i) (j : Port i) (x) (u : Port x) (hit : occurs (p i j) (Y x u)) :
      colour x = i.val+1 := by
    obtain ⟨w,eq⟩ := chain mono hit
    rw [diff x u,eq,eval_spell,eval_spell,Pattern.eval,Pattern.eval,set,
      t.pin θ h,signal,nodes,nodes,nodes,List.length_replicate]
    omega
  let leaf (q : Pattern rank H) := (flatten mono q).leaf
  have ids : ∀ i, colour i = i.val+1 := by
    apply matching (fun i j => Sum.inr (p i j.succ)) (leaf ∘ Z)
      (fun i j => leaf (Y i j)) colour
    · exact fun i j k e => t.distinct i j k (Sum.inr.inj e)
    · intro i j
      simpa only [in_flat mono,leaf,Function.comp_apply] using t.seen i j.succ
    · exact fun i j x u e => takes i j.succ x u ((in_flat mono _ _).mpr e)
  intro i j
  by_cases hit : ∃ b k, occurs (p b k) (Y i j)
  · obtain ⟨b,k,hit⟩ := hit
    have eq : b = i := Fin.ext (Nat.succ.inj ((takes _ _ _ _ hit).symm.trans (ids i)))
    subst b
    exact ⟨k,hit⟩
  · have unchanged : (Y i j).eval ρ = (Y i j).eval θ := by
      apply congr_eval
      intro a occ
      exact if_neg (show ¬∃ b k, p b k = a from fun ⟨b,k,e⟩ => hit ⟨b,k,e.symm ▸ occ⟩)
    have := diff i j
    rw [ids,unchanged,Nat.sub_self] at this
    contradiction

theorem read (i : Fin n) : ∃ w k, Y i 0 = spell w (.hole (p i k)) := by
  obtain ⟨k,hit⟩ := t.assigned mono i 0
  obtain ⟨w,h⟩ := chain mono hit
  exact ⟨w,k,h⟩

end Tests
end JCA.Groups
