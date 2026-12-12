import JCA.TwoVars.ShortTrace
import JCA.TwoVars.System

namespace JCA.TwoVars.Short
open Chains TwoRigid

variable {C S : Type} (P : Spec C S) (x : Data C)

/-- The left reading of Y must duplicate X. In the right reading,
    Y contains one acceptance test and the input prepended to X. -/
def system : Chains.System Bool (Symbol C S) Bool where
  goals := Counter.pair
  variables := Counter.pair
  constants := P.symbols
  base := .guard
  rules := rules P
  lhs _ := output
  rhs side := if side then
      .fork (.leaf (.inl (.check false P.accept))) (.fork (TreeTest.literal (dst false x)) a)
    else .fork a a

/-- These goals use no guards. Even if the duplicated left value
    collapses to an ok marker, its opposite reading cannot begin with
    a check literal. -/
theorem no_check {b i : Bool} {t u : Raw C S}
    (h : Spec.PlainTree b i t) :
    erase true t ≠ .fork (.leaf (.check false P.accept)) u := by
  cases h with
  | output | literal => intro e; cases e
  | node l _ =>
    intro e
    have k := (Data.fork.inj e).1
    cases l <;> cases k

theorem split (t u : Raw C S) :
    Linked P (Spec.left t t) (.fork (.leaf (.check false P.accept)) (.fork (dst false x) u)) ↔
      P.TestTree false t P.accept ∧ Linked P t (.fork (dst false x) u) := by
  constructor
  · intro h
    have shape : Spec.left t t = .fork t t ∨ ∃ b i, Spec.left t t = .leaf (.ok b i) := by
      unfold Spec.left
      split
      · split
        · exact .inr ⟨_,_,rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    rcases shape with e|⟨b,i,e⟩ <;> rw [e] at h
    · obtain ⟨k,g⟩ := link_fork h
      exact ⟨Spec.test_shape.mp ((test_link P _ _ _).mp k),g⟩
    · obtain ⟨w,l,r⟩ := h
      rw [read_left] at l
      exact (no_check P (Spec.plain_read w l) r).elim
  · rintro ⟨p,g⟩
    obtain ⟨l,l₀,l₁⟩ := (test_link P _ _ _).mpr (Spec.test_shape.mpr p)
    obtain ⟨r,r₀,r₁⟩ := g
    refine ⟨.fork l r,?_,?_⟩
    · rw [read_fork,l₀,r₀]
      rfl
    · rw [read_fork,l₁,r₁]
      rfl

theorem solves (d : Bool → Raw C S) :
    (system P x).Solves d ↔
      read P false (d true) = Spec.left (read P false (d false)) (read P false (d false)) ∧
      read P true (d true) = .fork (.leaf (.check false P.accept))
        (.fork (dst false x) (read P true (d false))) := by
  unfold Chains.System.Solves
  change (∀ b, Equates (rules P b) (d true) (value d ((system P x).rhs b))) ↔ _
  simp only [equates_iff,Bool.forall_bool]
  change (_ = read P false (.fork (d false) (d false)) ∧
    _ = read P true (.fork (.leaf (.check false P.accept))
        (.fork (value d (TreeTest.literal (dst false x))) (d false)))) ↔ _
  rw [TreeTest.value_literal,read_fork,read_fork,read_fork,read_dst]
  cases x <;> exact Iff.rfl

theorem links : (∃ d, (system P x).Solves d) ↔
    ∃ t u, P.TestTree false t P.accept ∧ Linked P t (.fork (dst false x) u) ∧ Linked P t u := by
  constructor
  · rintro ⟨d,h⟩
    have k := (split P x (read P false (d false)) (read P true (d false))).mp
      ⟨d true,(solves P x d).mp h⟩
    exact ⟨_,_,k.1,k.2,d false,rfl,rfl⟩
  · rintro ⟨t,u,h,g,w,rfl,rfl⟩
    obtain ⟨v,l,r⟩ := (split P x _ _).mpr ⟨h,g⟩
    let d : Bool → Raw C S := fun b => if b then v else w
    exact ⟨d,(solves P x d).mpr ⟨l,r⟩⟩

theorem complete (h : Aligned P x) : ∃ d, (system P x).Solves d := by
  obtain ⟨t,u,e,f,g⟩ := h
  apply (links P x).mpr
  refine ⟨src t,dst false u,?_,(picks_iff P t (.fork x u)).mpr f,(picks_iff ..).mpr g⟩
  rw [← e]
  exact P.test_src t false

end JCA.TwoVars.Short
