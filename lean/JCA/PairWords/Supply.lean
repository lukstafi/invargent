import JCA.PairWords.Rows

namespace JCA.PairWords
open Words Pattern Wire
open Groups (Port Ports)
variable {S : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (b : Letter rank) (w : Fin n → Word rank)
    (u : Ports n (Tree rank)) (r : Fin n → Tree rank)

def model : Wire n → Pattern rank ((i : Fin n) × Port i)
  | z i => lift (applyWord (w i) (low s b i))
  | h i j => hole ⟨i,j⟩
  | y i j => spell (w i) (hole ⟨i,j⟩)
  | rest i => lift (r i)

def play : Wire n → Tree rank
  | z i => applyWord (w i) (low s b i)
  | h i j => u i j
  | y i j => applyWord (w i) (u i j)
  | rest i => r i

theorem possible : inst (model s b w r) (play s b w u r) := by
  refine ⟨fun x => u x.1 x.2,fun x => ?_⟩
  cases x <;> simp [model,play,Pattern.eval]

theorem encode {sample : Clause rank n} (d : Holds sample (play s b w u r)) :
    HasAnswer (pre sample) (post s b n) := by
  refine ⟨_,graph (wires n) (model s b w r),?_⟩
  rw [(graph_presents listed _).eq]
  intro row
  cases row with
  | false =>
    refine ⟨⟨_,possible s b w (fun i _ => low s b i) r,(meet_iff _).mpr fun _ _ => rfl⟩,?_⟩
    rintro a ⟨θ,ha⟩ m
    apply (pins_iff s b a).mpr
    intro i j
    have eq := (meet_iff a).mp m i j
    simp only [ha,model,eval_spell,eval_lift,Pattern.eval] at eq ⊢
    exact left_cancel _ eq
  | true => exact ⟨⟨_,possible s b w u r,d⟩,by simp [post,Holds]⟩

end JCA.PairWords
