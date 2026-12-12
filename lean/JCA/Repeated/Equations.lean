import JCA.Repeated.Grammar
import JCA.Chains.Reduction

/- A second application of shifted histories. Separate systems of
   symmetric ground equations allow two unknowns and no colors. -/
namespace JCA.Repeated.Rigid
open Chains Binary History

variable {A B C U : Type}

def data (f : A → C) : T A → Data C
  | .atom a => .leaf (f a)
  | .pair x y => .fork (data f x) (data f y)

def fold (f : C → B) (op : B → B → B) : Data C → B
  | .leaf c => f c
  | .fork x y => op (fold f op x) (fold f op y)

theorem on_data (f : C → B) (op : B → B → B) (g : A → C) (x : T A) :
    fold f op (data g x) = x.fold (fun a => f (g a)) op := by
  induction x <;> simp_all [data,fold,T.fold]

theorem invariant {H : List (Hyp C)} (f : C → B) (op : B → B → B)
    (ok : ∀ e ∈ H, fold f op e.1 = fold f op e.2)
    {x y : Data C} (eq : Equates H x y) : fold f op x = fold f op y := by
  induction eq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | hyp e h => exact ok e h
  | fork _ _ ih jh => rw [fold,fold,ih,jh]

def literal {X : Type} : Data C → Term C X
  | .leaf a => .leaf (.inl a)
  | .fork x y => .fork (literal x) (literal y)

@[simp] theorem evaluate {X : Type} (d : X → Data C) (t : Data C) :
    value d (literal t) = t := by
  induction t <;> simp_all [literal,value]

/-- A congruence collapsing exactly the trees over a given family
    of constants to one representative constant. -/
def guard (letters : Cover A) (f : A → C) (a : A) : List (Hyp C) :=
  let z := Data.leaf (f a)
  (.fork z z,z) :: letters.items.map (fun x => (.leaf (f x),z))

theorem guarded (letters : Cover A) (f : A → C) (a : A) (x : Data C) :
    Equates (guard letters f a) x (.leaf (f a)) ↔ ∃ t, x = data f t := by
  let P := fun c => ∃ z, c = f z
  have h (z) : P (f z) := ⟨z,rfl⟩
  constructor
  · intro eq
    have valid : ∀ e ∈ guard letters f a, fold P And e.1 = fold P And e.2 := by
      simp only [guard,List.forall_mem_cons,List.forall_mem_map,fold]
      exact ⟨and_self _,fun i _ => propext ⟨fun _ => h _,fun _ => h _⟩⟩
    have typed : fold P And x := (invariant P And valid eq).symm ▸ h a
    clear eq
    induction x with
    | leaf c =>
      obtain ⟨i,rfl⟩ := typed
      exact ⟨.atom i,rfl⟩
    | fork l r ih jh =>
      obtain ⟨s,rfl⟩ := ih typed.1
      obtain ⟨t,rfl⟩ := jh typed.2
      exact ⟨.pair s t,rfl⟩
  · rintro ⟨t,rfl⟩
    induction t with
    | atom i =>
      exact .hyp (.leaf (f i),.leaf (f a)) (.tail _ (List.mem_map.mpr ⟨i,letters.complete i,rfl⟩))
    | pair x y ih jh =>
      exact .trans (.fork ih jh) (.hyp (.fork (.leaf (f a)) (.leaf (f a)),.leaf (f a)) (.head _))

end JCA.Repeated.Rigid
