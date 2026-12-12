import JCA.BinaryCode.Wide.Decode

namespace JCA.BinaryCode.Branching
open RationalReplay

variable {S X : Type} {r : S → Nat} (L : Branching r)
    (c : Rational.Tree r → Bool)

/-- Check only the current layer. A fork has two arbitrary children and
    copies of the chosen constant in all the remaining positions. -/
def Fits (t : Rational.Tree r) := ∃ g xs, t = L.build g xs

open Classical in
/-- An ill-formed node denotes an atom or the full binary tree, as
    prescribed by its colour. Identical subtrees share a colour. -/
noncomputable def colour : Decoder r bit where
  step t := if L.Fits t then L.step t else ⟨c t,fun _ => t⟩
  below := by
    intro t
    by_cases h : L.Fits t
    · rw [if_pos h]
      exact L.decoder.below t
    · rw [if_neg h]
      exact fun _ => .refl _

noncomputable def read := (L.colour c).decode

theorem read_bad (t : Rational.Tree r) (bad : ¬ L.Fits t) :
    L.read c t = Rational.Tree.node (c t) (fun _ => L.read c t) := by
  conv => lhs; rw [read,Decoder.unfold]
  simp only [colour]
  rw [if_neg bad]
  rfl

theorem read_good (g : Bool) (xs : Fin (bit g) → Rational.Tree r) :
    L.read c (L.build g xs) = Rational.Tree.node g (L.read c ∘ xs) := by
  have fits : L.Fits (L.build g xs) := ⟨g,xs,rfl⟩
  have eq : L.read c (L.build g xs) =
      Rational.Tree.node (L.step (L.build g xs)).1
        (fun i => L.read c ((L.step (L.build g xs)).2 i)) := by
    conv => lhs; rw [read,Decoder.unfold]
    simp only [colour]
    rw [if_pos fits]
    rfl
  rw [eq]
  cases g with
  | false =>
    rw [build,step_node,restrict,dif_neg L.different]
    apply congrArg
    funext i
    exact nomatch i
  | true =>
    rw [build,step_node,restrict,dif_pos rfl]
    apply congrArg
    funext i
    rcases Binary.Signature.two i with rfl | rfl <;> rfl

theorem read_term (p : Term X) (v : X → Rational.Tree r) :
    L.read c (Rational.eval v (L.term p)) = Rational.eval (L.read c ∘ v) p := by
  induction p with
  | hole => rfl
  | node g args ih =>
    rw [eval_node,read_good,Rational.eval]
    exact congrArg _ (funext ih)

def Agree (x y : Rational.Tree r) := ∀ c, L.read c x = L.read c y

theorem fits_agree {x y : Rational.Tree r} (h : L.Agree x y) (ok : L.Fits y) :
    L.Fits x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨g,ys,rfl⟩ := ok
  have e := h (fun _ => !g)
  rw [L.read_bad _ x bad,L.read_good] at e
  have d := (Rational.Tree.node.inj e).1
  cases g <;> contradiction

open Classical in
theorem agree_bad {x y : Rational.Tree r} (h : L.Agree x y) (bad : ¬ L.Fits x) :
    x = y := by
  have no : ¬ L.Fits y := fun a => bad (L.fits_agree h a)
  apply Classical.byContradiction
  intro ne
  have e := h (fun t => if x = t then true else false)
  rw [L.read_bad _ x bad,L.read_bad _ y no] at e
  have := (Rational.Tree.node.inj e).1
  simp [ne] at this

/-- Jointly these maps separate arbitrary rational trees. In particular,
    agreement detects differences in padding below a variable. -/
theorem agree {x y : Rational.Tree r} (h : L.Agree x y) : x = y := by
  apply Rational.Tree.bisim L.Agree _ h
  intro t u eq
  by_cases ok : L.Fits t
  · have also := L.fits_agree (x := u) (fun d => (eq d).symm) ok
    obtain ⟨g,xs,rfl⟩ := ok
    obtain ⟨j,ys,rfl⟩ := also
    have e := eq (fun _ => false)
    rw [read_good,read_good] at e
    obtain rfl := (Rational.Tree.node.inj e).1
    have next (i : Fin (bit g)) : L.Agree (xs i) (ys i) := by
      intro d
      have both := eq d
      rw [read_good,read_good] at both
      exact congrFun (eq_of_heq (Rational.Tree.node.inj both).2) i
    cases g with
    | false =>
      refine ⟨L.a,L.constArgs,L.constArgs,rfl,rfl,?_⟩
      intro i
      exact Fin.elim0 (Fin.cast L.nullary i)
    | true =>
      rw [build,build]
      refine ⟨L.f,_,_,rfl,rfl,?_⟩
      intro i
      unfold pad
      split
      · exact next _
      · split
        · exact next _
        · exact fun _ => rfl
  · obtain rfl := L.agree_bad eq ok
    obtain ⟨g,xs,rfl⟩ := Rational.Tree.cases t
    exact ⟨g,xs,xs,rfl,rfl,fun _ _ => rfl⟩

end JCA.BinaryCode.Branching
