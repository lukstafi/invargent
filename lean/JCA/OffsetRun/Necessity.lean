import JCA.OffsetRun.Slots

namespace JCA.OffsetRun.Coverage
open Offsets
variable {n m : Nat} {P : Type} {w : Fin n → P → Nat}

def Covers (t : Fin n → P → Nat) :=
  ∀ i (v : Int) (Z Y : Fin n → Int),
    (∀ j, (∃ x, v + t i j = Z x) ∨ ∃ x u, v + t i j = Y x + t x u) → v = Y i

/-- A proposed adversarial placement must keep the active group
    off its correct origin. The tested translation v is zero. -/
def Safe (i : Fin n) (p : Slot n) (z : Int) := p = (true,i) → z ≠ 0

def Hit (t : Fin n → P → Nat) (i : Fin n) (p : Slot n) (z : Int) (j : P) :=
  if p.1 then ∃ u, (t i j : Int) = z + t p.2 u else (t i j : Int) = z

theorem not_flat (h : Covers w) (i : Fin n) (j : P) : ∃ k, w i j ≠ w i k := by
  apply Classical.byContradiction
  intro none
  have eq := h i 0 (fun _ => w i j) (fun _ => 1) fun k =>
    Or.inl ⟨i,by have : w i j = w i k := Classical.byContradiction fun e => none ⟨k,e⟩; simp [this]⟩
  simp at eq

theorem hit_one (h : Covers w) (i : Fin n) (j : P) (p : Slot n) :
    ∃ z, Safe i p z ∧ Hit w i p z j := by
  obtain ⟨b,x⟩ := p
  cases b with
  | false => exact ⟨w i j,by simp [Safe,Hit]⟩
  | true =>
    obtain ⟨u,ne⟩ := not_flat h i j
    refine ⟨(w i j : Int)-w x u,?_,?_⟩
    · rintro eq
      have : x = i := congrArg Prod.snd eq
      subst x
      omega
    · simp only [Hit,if_true]
      exact ⟨u,by omega⟩

theorem impossible (h : Covers w) (i : Fin n) (f : P → Slot n)
    (each : ∀ p, ∃ z, Safe i p z ∧ ∀ j, f j = p → Hit w i p z j) : False := by
  obtain ⟨z,ok⟩ := Classical.skolem.mp each
  apply (ok (true,i)).1 rfl
  symm
  refine h i 0 (fun x => z (false,x)) (fun x => z (true,x)) ?_
  intro j
  cases eq : f j with
  | mk b x =>
    cases b with
    | false => exact .inl ⟨x,by simpa [Hit] using (ok (false,x)).2 j eq⟩
    | true => exact .inr ⟨x,by simpa [Hit] using (ok (true,x)).2 j eq⟩

theorem singleton (h : Covers w) (i : Fin n) (f : P → Slot n) (p : Slot n)
    (atMost : ∀ j k, f j = p → f k = p → j = k) :
    ∃ z, Safe i p z ∧ ∀ j, f j = p → Hit w i p z j := by
  by_cases present : ∃ j, f j = p
  · obtain ⟨j,e⟩ := present
    obtain ⟨z,safe,hit⟩ := hit_one h i j p
    exact ⟨z,safe,fun k eq => (atMost j k e eq) ▸ hit⟩
  · exact ⟨1,fun _ => by decide,fun k eq => (present ⟨k,eq⟩).elim⟩

/-- At most 2n ports can be covered one by one with a wrong origin. -/
theorem minimal (pos : 0 < n) {t : Fin n → Fin m → Nat} (h : Covers t) :
    2*n < m := by
  apply Nat.lt_of_not_ge
  intro le
  let i : Fin n := ⟨0,pos⟩
  let f := fun j : Fin m => slot (Fin.castLE le j)
  refine impossible h i f fun p => singleton h i f p ?_
  intro j k a b
  have e := slot_inj (a.trans b.symm)
  have val := congrArg Fin.val e
  exact Fin.ext val

end JCA.OffsetRun.Coverage
