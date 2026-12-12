import JCA.RationalReplay.Guarded

/- Each source constructor expands to a finite template with a constructor
   at its root. Guarding makes expansion meaningful on cycles as well. -/
namespace JCA.BinaryCode
open RationalReplay

abbrev Template {S T : Type} (r : S → Nat) (u : T → Nat) :=
  (f : S) → Pin u (Fin (r f))

namespace Template
variable {S T : Type} {r : S → Nat} {u : T → Nat} (F : Template r u)

def Realizes (x : Rational.Tree r) (y : Rational.Tree u) :=
  ∃ R : Rational.Tree r → Rational.Tree u → Prop, R x y ∧
    ∀ t v, R t v → ∃ f xs ys, t = Rational.Tree.node f xs ∧
      v = (F f).val ys ∧ ∀ i, R (xs i) (ys i)

theorem observe {f : S} {xs : Fin (r f) → Rational.Tree r} {y : Rational.Tree u}
    (h : Realizes F (Rational.Tree.node f xs) y) :
    ∃ ys, y = (F f).val ys ∧ ∀ i, Realizes F (xs i) (ys i) := by
  obtain ⟨R,p,step⟩ := h
  obtain ⟨g,as',ys,eq,encoded,next⟩ := step _ _ p
  obtain ⟨rfl,he⟩ := Rational.Tree.node.inj eq
  obtain rfl := eq_of_heq he
  exact ⟨ys,encoded,fun i => ⟨R,next i,step⟩⟩

/-- Simultaneously expand all descendants by guarded equations. -/
theorem total (x : Rational.Tree r) : ∃ y, Realizes F x y := by
  let I := {z // z ∈ Rational.Tree.descendants x}
  have layer (i : I) : ∃ (f : S) (args : Fin (r f) → I),
      i.val = Rational.Tree.node f (fun j => (args j).val) := by
    obtain ⟨f,a,h⟩ := Rational.Tree.cases i.val
    have mem := i.property
    rw [h] at mem
    exact ⟨f,fun j => ⟨a j,Rational.Tree.descendants_child mem j⟩,h⟩
  obtain ⟨g,existsArgs⟩ := Classical.skolem.mp layer
  obtain ⟨args,read⟩ := Classical.skolem.mp existsArgs
  let rhs := fun i => (F (g i)).sub (fun j => Pattern.hole (args i j))
  obtain ⟨z,hz⟩ := guarded_exists (Rational.Tree.descendants x).attach
    (List.mem_attach _) rhs
  let root : I := ⟨x,Rational.Tree.mem_descendants _⟩
  refine ⟨z root,fun t v => ∃ i : I, t = i.val ∧ v = z i,⟨root,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  refine ⟨g i,fun j => (args i j).val,fun j => z (args i j),read i,?_,
    fun j => ⟨args i j,rfl,rfl⟩⟩
  exact (hz i).trans (Pin.val_sub _ _ _)

private def Shared (y z : Rational.Tree u) :=
  ∃ (V : Type) (p : Pattern u V) (v w : V → Rational.Tree u),
    y = Rational.eval v p ∧ z = Rational.eval w p ∧
    ∀ i, ∃ x, Realizes F x (v i) ∧ Realizes F x (w i)

theorem unique {x : Rational.Tree r} {y z : Rational.Tree u}
    (a : Realizes F x y) (b : Realizes F x z) : y = z := by
  apply Rational.Tree.bisim (Shared F) _ ⟨Unit,.hole (),fun _ => y,fun _ => z,
    rfl,rfl,fun _ => ⟨x,a,b⟩⟩
  rintro _ _ ⟨V,p,v,w,rfl,rfl,step⟩
  cases p with
  | hole i =>
    obtain ⟨t,p,q⟩ := step i
    obtain ⟨f,args,rfl⟩ := Rational.Tree.cases t
    obtain ⟨ys,hy,hys⟩ := observe F p
    obtain ⟨zs,hz,hzs⟩ := observe F q
    exact ⟨(F f).head,_,_,hy,hz,fun j =>
      ⟨_,(F f).args j,ys,zs,rfl,rfl,fun k => ⟨args k,hys k,hzs k⟩⟩⟩
  | node f args =>
    exact ⟨f,fun i => Rational.eval v (args i),fun i => Rational.eval w (args i),
      rfl,rfl,fun i => ⟨V,args i,v,w,rfl,rfl,step⟩⟩

noncomputable def encode (x : Rational.Tree r) := (total F x).choose

theorem encode_node (f : S) (args : Fin (r f) → Rational.Tree r) :
    encode F (.node f args) = (F f).val (fun i => encode F (args i)) := by
  obtain ⟨ys,eq,h⟩ := observe F (total F (.node f args)).choose_spec
  have same : ys = fun i => encode F (args i) :=
    funext fun i => unique F (h i) (total F _).choose_spec
  exact eq.trans (congrArg (F f).val same)

end Template
end JCA.BinaryCode
