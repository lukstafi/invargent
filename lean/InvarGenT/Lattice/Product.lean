import InvarGenT.Lattice.Point

namespace InvarGenT.Lattice
variable {p : Order} {I : Type} [Inhabited I]

def cube (I : Type) [Inhabited I] : DL where
  V := I → Bool
  le x y := ∀ i, x i → y i
  bot _ := false
  top _ := true
  meet x y i := x i && y i
  join x y i := x i || y i
  refl _ _ h := h
  trans h g i v := g i (h i v)
  antisymm h g := funext fun i => Bool.eq_iff_iff.mpr ⟨h i,g i⟩
  least := by simp
  greatest := by simp
  strict h := Bool.noConfusion (h default rfl)
  lower := by simp [forall_and]
  upper := by simp [or_imp,forall_and]
  distrib x _ _ := by funext i; cases h : x i <;> simp [h]

namespace Point
variable (f : I → Point p)

def product : Model p where
  d := cube I
  g j i := (f i).w.val.getMsbD j
  order j hj k hk le i := (f i).w.property ⟨j,hj⟩ ⟨k,hk⟩ le

def assignment (x : Name) : (product f).d.V := fun i => (f i).env x

theorem compute (t : Tree p) (i : I) :
    (show I → Bool from t.eval (product f) (assignment f)) i = (f i).val t := by
  induction t with
  | name | gen | top | bot => rfl
  | meet l r ih jh =>
    exact congr (congrArg Bool.and ih) jh
  | join l r ih jh =>
    exact congr (congrArg Bool.or ih) jh

theorem edge (e : Edge p) :
    e.holds (product f) (assignment f) ↔ ∀ i, e.holds (f i).atBit (f i).env := by
  exact forall_congr' fun i => imp_congr
    (iff_of_eq (congrArg (· = true) (compute f e.left i)))
    (iff_of_eq (congrArg (· = true) (compute f e.right i)))

theorem combine {es : List (Edge p)} (h : ∀ i, (f i).satisfies es) :
    Satisfies (product f) (assignment f) es :=
  fun e m => (edge _ _).mpr fun i => h i e m

end Point
end InvarGenT.Lattice
