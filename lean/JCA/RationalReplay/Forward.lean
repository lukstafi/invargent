import JCA.RationalReplay.Slots
import JCA.RationalMGU.Projection

namespace JCA.RationalReplay
variable {S Q X H I : Type} {rank : S → Nat}
  {l r : Q → Pin rank X} {C D : Constraint rank (Q ⊕ X)}

theorem generated_of_step {P : Rational.Presentation rank X H I}
    {u v : Q → Rational.Tree rank} {a b : H → Rational.Tree rank}
    {z w : I → Rational.Tree rank} (left : Rational.Step P a z)
    (right : Rational.Step P b w) (params : ∀ h, Generated u v (a h) (b h)) (i : I) :
    Generated u v (z i) (w i) := by
  let R := fun x y => Generated u v x y ∨ ∃ j, x = z j ∧ y = w j
  refine ⟨R,Or.inr ⟨i,rfl,rfl⟩,?_⟩
  have casesGen (x y) (h : Generated u v x y) :
      (∃ q, x = u q ∧ y = v q) ∨ ∃ f xs ys, x = Rational.Tree.node f xs ∧
        y = Rational.Tree.node f ys ∧ ∀ k, R (xs k) (ys k) := by
    rcases h.cases with slot | ⟨f,xs,ys,hx,hy,next⟩
    · exact Or.inl slot
    · exact Or.inr ⟨f,xs,ys,hx,hy,fun k => Or.inl (next k)⟩
  rintro x y (h | ⟨j,rfl,rfl⟩)
  · exact casesGen x y h
  rw [left j,right j]
  cases P.nodes j with
  | inl h => exact casesGen _ _ (params h)
  | inr d =>
    obtain ⟨f,args⟩ := d
    exact Or.inr ⟨f,_,_,rfl,rfl,fun k => Or.inr ⟨args k,rfl,rfl⟩⟩

theorem generated_frozen (a : S) (nullary : rank a = 0) (pick : H → Option Q)
    (v w : X → Rational.Tree rank) (h : H) :
    Generated (ports l v) (ports r w) (ports (freeze a nullary pick l) v h)
      (ports (freeze a nullary pick r) w h) := by
  unfold ports freeze
  cases pick h with
  | some q => exact (GeneratedF.slot (l := ports l v) (r := ports r w) q).generated
  | none =>
    apply GeneratedF.generated
    apply GeneratedF.node a
    exact fun j => nomatch (nullary ▸ j : Fin 0)

def roster (qs : List Q) (xs : List X) : List (Q ⊕ X) :=
  qs.map Sum.inl ++ xs.map Sum.inr

theorem cover {qs : List Q} {xs : List X} (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs) :
    ∀ i, i ∈ roster qs xs := by
  rintro (q | x) <;> simp [roster,allQ,allX]

/-- A single raw answer gives a pair of observations. Every coordinate
    pair unfolds in lockstep until it reaches a designated slot. -/
theorem forward (a : S) (nullary : rank a = 0) (qs : List Q) (xs : List X)
    (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs)
    (different : ∀ q, (l q).head ≠ (r q).head)
    (separate : ∀ v w i j, ports l v i = ports l v j → ports r w i = ports r w j → i = j)
    (yes : Answer qs l r C D) :
    ∃ v w, Row l C v ∧ Row r D w ∧ ∀ x, Generated (ports l v) (ports r w) (v x) (w x) := by
  obtain ⟨B,E,left,right⟩ := yes
  obtain ⟨I,P,eq⟩ := Rational.present_of_sat (roster qs xs) (cover allQ allX)
    left.1.choose_spec.1
  have same : Rational.projects E = Rational.Inst P := funext fun x => propext (eq x)
  rw [same] at left right
  obtain ⟨slot,roots,distinct⟩ := slots allQ different separate left right
  obtain ⟨pick,inv⟩ := pick_slots distinct
  obtain ⟨z,hz,h⟩ := replay allQ left _ (freeze_linked roots inv a nullary l)
  obtain ⟨w,hw,h'⟩ := replay allQ right _ (freeze_linked roots inv a nullary r)
  exact ⟨_,_,h,h',fun x => generated_of_step hz hw (generated_frozen a nullary pick _ _)
    (P.root (.inr x))⟩

end JCA.RationalReplay
