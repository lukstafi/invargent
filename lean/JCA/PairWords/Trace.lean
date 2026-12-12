import JCA.PairWords.Menus

namespace JCA.PairWords
open Words Wire
open Groups (Port)
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    {s : Signature rank} {b : Letter rank}
    {f : A → Nat} {gs : Fin k → Gate A (Fin m)} {v : Wire (extent m k) → Tree rank}
    {w : Group m k → Word rank} {u : Group m k → Tree rank}
    (c : Protocol s b f gs v u) (read : Read s b v w)

def out (v : Wire (extent m k) → Tree rank) (j : Fin k) (r : Fin 4) := v (y (cell m j r) 0)

include c

theorem lead (j : Fin k) {r} (notX : r ≠ 0) : leading (m := m) v j r = special s b j.val := by
  rw [leading,c.atH,Fin.val_zero,other _ _ _ _ _ notX]

omit c in
theorem tailEq {j : Fin k} {r a} (admit : accepts gs j r a)
    (starts : ∃ u, leading (m := m) v j r = applyWord u (special s b j.val)) :
    ∃ z, selected s b (v := v) j r a = applyWord z (value s b a) := by
  rcases admit with (rfl|⟨q,rfl⟩)|rfl|rfl
  · exact ⟨[],rfl⟩
  · exact ⟨[],rfl⟩
  · exact ⟨[],rfl⟩
  · exact starts

include read
variable (ne : s.g ≠ b)
include ne

theorem twinValue (j : Fin k) (eq : v (y (cell m j 1) 0) = v (y (cell m j 3) 0)) :
    out (m := m) v j 1 = applyWord (w (cell m j 1)) (special s b j.val) := by
  obtain ⟨a,ha,t⟩ := menu s b c read j 1 0
  obtain ⟨d,hd,u⟩ := menu s b c read j 3 0
  rw [t,u] at eq
  obtain ⟨x,hx⟩ := tailEq (s := s) (b := b) (v := v) ha ⟨[],lead c j (by decide)⟩
  obtain ⟨z,hz⟩ := tailEq (s := s) (b := b) (v := v) hd ⟨[],lead c j (by decide)⟩
  rw [hx,hz,← apply_append,← apply_append] at eq
  have e := unique s b ne eq
  subst d
  rw [shared (by decide) ha hd] at t
  rw [out,t,selected,lead c _ (by decide)]

/-- Only the first marker of the left group can produce an ending
    allowed by the result group. Its value is the entire right output. -/
theorem fromProduct (j : Fin k) (eq : v (y (cell m j 0) 0) = v (y (cell m j 2) 0)) :
    out (m := m) v j 1 = applyWord (w (cell m j 1)) (special s b j.val) := by
  obtain ⟨a,ha,t⟩ := menu s b c read j 0 0
  obtain ⟨d,hd,r⟩ := menu s b c read j 2 0
  rw [t,r] at eq
  obtain ⟨z,hz⟩ := tailEq (s := s) (b := b) (v := v) hd ⟨[],lead c j (by decide)⟩
  rw [hz,← apply_append] at eq
  have force : a = .gate j.val := by
    apply Classical.byContradiction
    intro miss
    have same : selected s b (v := v) j 0 a = value s b a := by
      rcases ha with (rfl|⟨_,rfl⟩)|rfl|rfl <;> first | rfl | contradiction
    rw [same] at eq
    have ed := unique s b ne eq
    subst d
    exact miss (shared (by decide) ha hd)
  obtain ⟨e,he,yVal⟩ := menu s b c read j 1 0
  obtain ⟨u',hu⟩ := tailEq (s := s) (b := b) (v := v) he ⟨[],lead c j (by decide)⟩
  have src : leading (m := m) v j 0 = v (y (cell m j 1) 0) := c.useY j
  rw [force,selected,src,yVal,hu,← apply_append,← apply_append] at eq
  have ed := unique s b ne eq
  subst d
  rw [shared (by decide) he hd] at yVal
  rw [out,yVal,selected,lead c _ (by decide)]

theorem rightValue (j : Fin k) :
    out (m := m) v j 1 = applyWord (w (cell m j 1)) (special s b j.val) :=
  (c.either j).elim (twinValue c read ne j) (fromProduct c read ne j)

theorem gateEnd (j : Fin k) (r) :
    ∃ u, leading (m := m) v j r = applyWord u (special s b j.val) := by
  by_cases e : r = 0
  · subst r
    exact ⟨_,(c.useY j).trans (rightValue c read ne j)⟩
  · exact ⟨[],lead c j e⟩

theorem transfer (j : Fin k) (r : Fin 4) (hr : r ≠ 3) :
    w (cell m j r) = w (home gs j r) := by
  obtain ⟨a,ha,t⟩ := menu s b c read j r (second _)
  obtain ⟨d,hd,u⟩ := base_menu s b c read (source (gs j) r) (send _ (cell m j r))
  have eq := c.copy j r hr
  simp only [Equal,link,Pattern.eval,home] at eq
  rw [t,u] at eq
  obtain ⟨x,hx⟩ := tailEq (s := s) (b := b) (v := v) ha (gateEnd c read ne j r)
  have same := eq
  rw [hx,← apply_append] at same
  have e := unique s b ne same
  subst d
  rw [related ha hd] at eq
  simp only [selected] at eq
  exact right_cancel _ eq

theorem starts (j : Fin k) :
    w (cell m j 1) = [] ∨ ∃ z, w (cell m j 1) = s.g :: z := by
  have e := (c.useY j).trans (rightValue c read ne j)
  rw [c.atH,Fin.val_zero,first] at e
  cases t : w (cell m j 1) with
  | nil => exact .inl rfl
  | cons a z =>
    rw [t,applyWord] at e
    exact .inr ⟨z,by rw [(next_inj e).1]⟩

end JCA.PairWords
