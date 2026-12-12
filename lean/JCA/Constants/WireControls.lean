import JCA.Constants.Produce
import JCA.Constants.Three

namespace JCA.Constants.Verifier.Examples
open DAG Pattern

abbrev rank : Fin 2 → Nat := fun _ => 0
def only : ∀ s, rank s = 0 := fun _ => rfl
def K : Pair rank := ⟨0,1,rfl,rfl,by decide⟩

def U (_ : Fin 1) := False
instance : DecidablePred U := fun _ => isFalse id

def D (i : Fin 2) : Constraint rank (Fin 1) := [pin (atom i rfl) 0]
def C (_ : Fin 2) : Constraint rank (Fin 1) := []

def source := sourceOf only U D C
def proofBits := payload only (n := 1) hole

-- The answer leaves x unconstrained. Each implication binds x to
-- its own constant. The strategy therefore needs one promoted input.
theorem success : (execute only source proofBits).1 := by
  apply (payload_iff only U D C K.alphabet hole).mpr
  constructor
  · exact ⟨fun _ _ => rfl,fun i j eq =>
      by obtain rfl := hole.inj eq; exact ⟨Fin.le_refl _,rfl⟩⟩
  · intro i
    exact ⟨⟨fun _ => atom i rfl,⟨fun _ => atom i rfl,fun _ => rfl⟩,
      by simp [D,Holds,pin,eval]⟩,by simp [C,Holds]⟩

theorem produced : produce only U D C [0,1] = some proofBits := by decide

-- The exact same plan loses its scope permission without promotion.
def missing := (witness rank 1).pack (mask U,⟨⟨1,by decide⟩,plan only hole⟩)

theorem needs_input : ¬(execute only source missing).1 := by
  rw [((polynomial_verifier only K.alphabet _).1 _).1,source,sourceOf,machine_pack only]
  let W : Witness rank 1 := (mask U,⟨⟨1,by decide⟩,plan only hole⟩)
  change ¬bitCheck (mask U) (family only D C) ((witness rank 1).pack W)
  rw [bitCheck,((witness rank 1).exactly_iff _ W).mpr rfl]
  change ¬verify (mask U) (mask U) (family only D C) (plan only hole)
  rw [verify_iff K.alphabet _ _ (represents ..) (realizes only _),universal_mask]
  exact fun h => (h.2.1.2 0 (fun x => x) 0 rfl).1

example : (machine rank source []) = false := by decide
example : (machine rank source (proofBits ++ [true])) = false := by decide
example : (machine rank (source ++ [false]) proofBits) = false := by decide
example : (machine rank source (List.replicate 100 false)) = false := by decide

def edge : GraphData := ⟨2,[(0,1)]⟩
def loop : GraphData := ⟨1,[(0,0)]⟩

example : Language rank (reduce only K (graphCodec.pack edge)) := by
  rw [reduced,three_iff]
  exact ⟨fun v => v.castLE (by decide),by decide⟩

example : ¬Language rank (reduce only K (graphCodec.pack loop)) := by
  rw [reduced,three_iff]
  rintro ⟨_,proper⟩
  exact proper ⟨0,by decide⟩ rfl

end JCA.Constants.Verifier.Examples
