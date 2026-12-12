import JCA.BinaryInput.Check

namespace JCA.BinaryInput.Controls
open DAG Binary.Signature

def name : Expr 1 := .hole 0
def constant : Eqn arity (Fin 1) := ⟨name,lit⟩
def cycle : Eqn arity (Fin 1) := ⟨name,fork name name⟩

/-- The two rows activate at different trees, the atom and the
    infinite tree of forks. Negative changes just the final equation. -/
def positive : Question 1 :=
  ⟨fun b => if b then cycle else constant,fun b => if b then cycle else constant⟩
def negative : Question 1 := ⟨positive.D,fun _ => constant⟩

-- Header 10. The two possible equations are 00 10 and 00 11 00 00.
def yes : Bits :=
  [true,false,
   false,false,true,false, false,false,true,false,
   false,false,true,true,false,false,false,false,
   false,false,true,true,false,false,false,false]

def no : Bits :=
  [true,false,
   false,false,true,false, false,false,true,false,
   false,false,true,true,false,false,false,false,
   false,false,true,false]

theorem yes_bits : codec.pack ⟨1,positive⟩ = yes := rfl
theorem no_bits : codec.pack ⟨1,negative⟩ = no := rfl

theorem read_yes : decode yes = some ⟨1,positive⟩ := (decode_iff ..).mpr yes_bits.symm
theorem read_no : decode no = some ⟨1,negative⟩ := (decode_iff ..).mpr no_bits.symm

def atom : Rational.Tree arity := Rational.Tree.node false Fin.elim0
def graph (_ : Unit) : Σ f, Fin (arity f) → Unit := ⟨true,fun _ => ()⟩
def infinite : Rational.Tree arity := Rational.Tree.coiter graph [()] (by simp) ()

theorem root : infinite = Rational.Tree.node true (fun _ => infinite) :=
  Rational.Tree.unfold_coiter graph [()] (by simp) ()

theorem admitted : positive.Yes := by
  refine ⟨Empty,[],fun b => ⟨?_,fun _ _ h => h⟩⟩
  refine ⟨fun _ => if b then infinite else atom,⟨Empty.elim,by simp [Rational.Holds]⟩,?_⟩
  intro e m
  obtain rfl := List.mem_singleton.mp m
  cases b
  · rfl
  · simpa [positive,cycle,name,fork,Rational.eval] using root

theorem denied : ¬ negative.Yes := by
  rintro ⟨B,E,h⟩
  obtain ⟨v,m,active⟩ := (h true).1
  have left := active _ (.head _)
  have right := (h true).2 v m active _ (.head _)
  have neq := left.symm.trans right
  simp only [negative,positive,cycle,constant,if_true,name,lit,fork,Rational.eval] at neq
  exact Bool.noConfusion (Rational.Tree.node.inj neq).1

theorem accepts : ∃ k, accept yes k = true := by
  rw [← yes_bits,accept_pack]
  exact admitted

theorem rejects (k : Nat) : accept no k = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact denied ((accept_pack ⟨1,negative⟩).mp ⟨k,by rwa [no_bits]⟩)

#guard accept yes 1
#guard !accept no 1
#guard (decode []).isNone
#guard (decode yes.dropLast).isNone
#guard (decode (yes ++ [false])).isNone
-- The header now declares zero names, but the first term uses index zero.
#guard (decode yes.tail).isNone

end JCA.BinaryInput.Controls
