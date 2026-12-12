import JCA.PairWords.Rows

namespace JCA.PairWords
open Words Pattern Monadic
open Groups (Port Ports width matching)
variable {S H : Type} {rank : S → Nat} {n : Nat}

/-- Treat the common datum on the same footing as its copies. -/
abbrev Place (i : Fin n) := Option (Port i)
abbrev Family (n : Nat) (X : Type) := (i : Fin n) → Place i → X

structure Test (s : Signature rank) (b : Letter rank) (p : Ports n H)
    (Y : Family n (Pattern rank H)) : Prop where
  distinct : ∀ i j k, p i j = p i k → j = k
  sat : ∃ θ, ∀ i j, (Y i j).eval θ = (Y i none).eval θ
  pin : ∀ θ, (∀ i j, (Y i j).eval θ = (Y i none).eval θ) →
    ∀ i j, θ (p i j) = low s b i

namespace Test
variable {s : Signature rank} {b : Letter rank} {p : Ports n H} {Y : Family n (Pattern rank H)}
    (t : Test s b p Y) (ne : s.g ≠ b) (mono : Mono rank)
include t

theorem seen (i : Fin n) (j : Port i) : ∃ x u, occurs (p i j) (Y x u) := by
  classical
  obtain ⟨θ,h⟩ := t.sat
  apply Classical.byContradiction
  intro miss
  let ρ (a) := if a = p i j then s.base else θ a
  have keep (x u) : (Y x u).eval ρ = (Y x u).eval θ := by
    apply congr_eval
    intro a hit
    exact if_neg (show a ≠ p i j from fun eq => miss ⟨x,u,eq ▸ hit⟩)
  have eq := t.pin ρ (fun x u => by rw [keep,h,keep]) i j
  obtain ⟨v,hv⟩ := low_shape s b i
  rw [show ρ (p i j) = s.base from if_pos rfl,hv] at eq
  have e : s.a = b.val := (Tree.node.inj eq).1
  have a := s.arity
  rw [e,b.property] at a
  contradiction

include ne mono

/-- A group containing a marker of colour i ends in the low label i.
    The strictly spaced group sizes force every colour to its own group. -/
theorem layout : (∀ i j x u, occurs (p i j) (Y x u) → i = x) ∧
    ∃ w : Fin n → Word rank, ∀ i u, ∀ θ,
      (∀ x v, (Y x v).eval θ = (Y x none).eval θ) →
      (Y i u).eval θ = applyWord (w i) (low s b i) := by
  classical
  obtain ⟨θ,hθ⟩ := t.sat
  let ends (x i : Fin n) := ∃ w, (Y x none).eval θ = applyWord w (low s b i)
  let colour (x : Fin n) := if h : ∃ i, ends x i then h.choose.val + 1 else 0
  have on (i j x u) (hit : occurs (p i j) (Y x u)) : colour x = i.val + 1 := by
    obtain ⟨w,e⟩ := chain mono hit
    have eq : (Y x none).eval θ = applyWord w (low s b i) := by
      rw [← hθ x u,e,eval_spell,Pattern.eval,t.pin θ hθ]
    have m : ∃ a, ends x a := ⟨i,w,eq⟩
    obtain ⟨v,hv⟩ := m.choose_spec
    rw [show colour x = m.choose.val + 1 from dif_pos m,
      low_unique s b ne (hv.symm.trans eq)]
  let leaf (q : Pattern rank H) := (flatten mono q).leaf
  have ids : ∀ i, colour i = i.val + 1 := by
    apply matching (fun i j => Sum.inr (p i j.succ)) (fun i => leaf (Y i none))
      (fun i u => leaf (Y i (some u))) colour
    · exact fun i j k e => Fin.ext (Nat.succ.inj
        (congrArg Fin.val (t.distinct _ _ _ (Sum.inr.inj e))))
    · intro i j
      obtain ⟨x,u,r⟩ := t.seen i j.succ
      cases u with
      | none => exact .inl ⟨x,(in_flat mono _ _).mp r⟩
      | some u => exact .inr ⟨x,u,(in_flat mono _ _).mp r⟩
    · exact fun i j x u e => on i j.succ x (some u) ((in_flat mono _ _).mpr e)
  have loc (i j x u) (hit : occurs (p i j) (Y x u)) : i = x :=
    Fin.ext (Nat.succ.inj ((on i j x u hit).symm.trans (ids x)))
  refine ⟨loc,?_⟩
  have read (i : Fin n) : ∃ w : Word rank, ∀ k ρ,
      (∀ x v, (Y x v).eval ρ = (Y x none).eval ρ) →
        (Y i k).eval ρ = applyWord w (low s b i) := by
    obtain ⟨x,u,hit⟩ := t.seen i 0
    have := loc i 0 x u hit
    subst x
    obtain ⟨w,eq⟩ := chain mono hit
    exact ⟨w,fun k ρ h => by rw [h,← h i u,eq,eval_spell,Pattern.eval,t.pin ρ h]⟩
  exact Classical.skolem.mp read

end Test
end JCA.PairWords
