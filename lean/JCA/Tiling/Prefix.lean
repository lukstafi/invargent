import JCA.Tiling.Syntax

namespace JCA.Tiling.Net.Index
open TwoObservations Binary.Signature

variable {X S T' E C' A B : Type} {N : Net S T' E C' A B} {F : N.Facts} (J : N.Index F)

noncomputable def tape (v : N.Input → Ground) : J.V → T :=
  Fin.addCases (motive := fun _ => T)
    (fun i => encode (v (J.inputs.items.get i))) (fun _ => atom)

@[simp] theorem tape_input (v : N.Input → Ground) (h : N.Input) :
    J.tape v (J.input h) = encode (v h) := by
  rw [tape,input,Fin.addCases_left,get_ix]

theorem input_U (h : N.Input) : J.U (J.input h) := (ix J.inputs h).isLt

theorem common_input (R : N.Ranks) :
    ∃ g, ∀ row, JCA.Holds (J.D row) g := by
  refine ⟨J.tape R.input,?_⟩
  have eq : J.values (J.tape R.input) = R.input := by funext x; simp [values]
  intro row
  rw [holds_D,eq]
  exact R.compatible row

noncomputable def unroll (P : J.V → Pattern arity X) : N.Tuple X where
  inputs h := parse (P (J.input h))
  outputs := {
    check k j := parse (P (J.check k j))
    transfer e b := parse (P (J.transfer e b)) }

theorem read_inputs (P : J.V → Pattern arity X) (g : J.V → T)
    (f : X → T) (eq : ∀ i, g i = (P i).eval f) :
    J.values g = (J.unroll P).atInputs (fun x => decode (f x)) := by
  funext h
  exact (congrArg decode (eq _)).trans (parsed _ _)

theorem read_outputs (P : J.V → Pattern arity X) (g : J.V → T)
    (f : X → T) (eq : ∀ i, g i = (P i).eval f) :
    J.result g = (J.unroll P).outputs.sub (fun x => decode (f x)) := by
  simp only [result,eq,parsed,unroll,Output.sub]

theorem to_tuple (P : J.V → Pattern arity X) (fresh : Fresh J.U P)
    (answer : Answers J.D J.C (inst P)) : (J.unroll P).Answer F := by
  obtain ⟨play,legal,realizes⟩ := (prefix_criterion J.U P atom false true (by decide)).mpr fresh
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨f,eq⟩ := realizes (J.tape v)
    refine ⟨_,(J.read_inputs P _ f eq).symm.trans ?_⟩
    funext h
    rw [values,legal.1 _ _ (J.input_U h),tape_input,decode_encode]
  · intro row f premise
    let g := fun i => (P i).eval (fun x => encode (f x))
    have data := J.read_inputs P g (fun x => encode (f x)) (fun _ => rfl)
    have results := J.read_outputs P g (fun x => encode (f x)) (fun _ => rfl)
    simp only [decode_encode] at data results
    rw [← data] at premise
    rw [← data,← results,← holds_C]
    exact (answer row).2 g ⟨_,fun _ => rfl⟩ ((J.holds_D _ _).mpr premise)
  · intro row
    obtain ⟨g,⟨f,eq⟩,p⟩ := (answer row).1
    rw [holds_D,J.read_inputs P g f eq] at p
    exact ⟨_,p⟩

def body (o : N.Output N.Input) : N.Out → Tiling.Term N.Input
  | (.inl k,j) => o.check k j
  | (.inr e,b) => o.transfer e b

/-- Input coordinates are a single initial block. Repeated names in
    enumeration lists can leave unused coordinates in either block. -/
noncomputable def roll (o : N.Output N.Input) : J.V → Pattern arity J.V :=
  Fin.addCases (motive := fun _ => Pattern arity J.V)
    (fun i => .hole (Fin.castAdd _ i))
    (fun i => write J.input (body o (J.outputs.items.get i)))

theorem copies (o : N.Output N.Input) (i : J.V) (h : J.U i) :
    J.roll o i = .hole i := by
  let j : Fin J.inputs.items.length := ⟨i.val,h⟩
  have eq : i = Fin.castAdd J.outputs.items.length j := Fin.ext rfl
  rw [eq,roll,Fin.addCases_left]

theorem fresh (o : N.Output N.Input) : Fresh J.U (J.roll o) := by
  intro i hi
  refine ⟨i,J.copies o i hi,?_⟩
  intro k earlier occ
  have hk : J.U k := Nat.lt_trans earlier hi
  rw [J.copies _ k hk] at occ
  have same : i = k := occ
  omega

theorem roll_output (o : N.Output N.Input) (k : N.Out) :
    J.roll o (J.output k) = write J.input (body o k) := by
  rw [roll,output,Fin.addCases_right,get_ix]

theorem make (o : N.Output N.Input) (R : N.Ranks) (ok : N.Relevant F o) :
    Answers J.D J.C (inst (J.roll o)) := by
  have inputs (g f : J.V → T) (eq : ∀ i, g i = (J.roll o i).eval f) :
      J.values g = J.values f := by
    funext h
    rw [values,eq,J.copies o _ (J.input_U _)]
    rfl
  intro row
  constructor
  · let f := J.tape R.input
    let g := fun i => (J.roll o i).eval f
    refine ⟨g,⟨f,fun _ => rfl⟩,?_⟩
    have v : J.values f = R.input := by funext h; simp [values,f]
    rw [holds_D,inputs g f (fun _ => rfl),v]
    exact R.compatible row
  · rintro g ⟨f,eq⟩ premise
    have observed : J.result g = o.sub (J.values f) := by
      simp only [result,eq,check,transfer,roll_output,written,body,Output.sub]
      rfl
    rw [holds_D,inputs _ _ eq] at premise
    rw [holds_C,inputs _ _ eq,observed]
    exact ok row _ premise

theorem prefix_iff (R : N.Ranks) :
    HasPrefixAnswer J.U J.D J.C ↔ Nonempty (N.Arrays F) := by
  rw [prefix_patterns _ Tiling.alphabet]
  constructor
  · rintro ⟨X,P,fresh,h⟩
    exact (Net.compatible_iff F R).mp ⟨X,_,J.to_tuple P fresh h⟩
  · rintro ⟨W⟩
    exact ⟨J.V,_,J.fresh W.output,J.make W.output R ((N.relevant_iff _ _).mpr W.tests)⟩

end JCA.Tiling.Net.Index

namespace JCA.Tiling.Torus

/-- Two finite conjunctions per implication, with actual ranked term
    syntax for the problem and arbitrary equational answers. -/
theorem prefix_iff {B : Type} {n m : Nat} {D : Domino B m}
    (J : (net n D).Index (Fact n D)) :
    HasPrefixAnswer J.U J.D J.C ↔ ∃ G, D.Tiled n G :=
  (J.prefix_iff (ranks n D)).trans (arrays_iff D n)

end JCA.Tiling.Torus
