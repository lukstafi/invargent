import JCA.PairWords.Supply
import JCA.PairWords.High

namespace JCA.PairWords
open Words Wire
open Groups (Port Ports)
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (gs : Fin k → Gate A (Fin m)) (σ : Fin m → List A)

def assignment (i : Group m k) :=
  Code.encode s b f (σ (blocks id (fun j r => source (gs j) r) i))

theorem supply (j : Fin k) : ∃ t, next s.g (next s.g t) =
    applyWord (assignment s b f gs σ (cell m j 1)) (special s b j.val) := by
  obtain ⟨a,e⟩ := special_shape s b j.val
  unfold assignment
  rcases Code.good s b f (σ (blocks id (fun j r => source (gs j) r) (cell m j 1))) with
    zero | ⟨x,h⟩
  · rw [zero,e]; exact ⟨a,rfl⟩
  · rw [h]; exact ⟨_,rfl⟩

theorem forward (ok : ∀ j, (gs j).Holds σ) :
    HasAnswer (pre (sample s b f gs)) (post s b (extent m k)) := by
  let w := assignment s b f gs σ
  obtain ⟨t,ht⟩ := Classical.skolem.mp (supply s b f gs σ)
  let r := blocks (fun _ : Fin m => s.base) (fun j _ => t j)
  let p : Ports (extent m k) (Tree rank) := fun i j => targets s b gs r i j.val
  let v := play s b w p r
  have Y (j) (a : Fin 4) (ha : a ≠ 0) : v (y (cell m j a) 0) =
      applyWord (w (cell m j a)) (special s b j.val) := by
    simp only [v,play,p,Fin.val_zero,other s b gs r j ha]
  have H (j) : v (h (cell m j 0) 0) =
      applyWord (w (cell m j 1)) (special s b j.val) := by
    simp only [v,play,p,Fin.val_zero,first]
    simp only [r,on_cell,ht,w]
  have X (j) : v (y (cell m j 0) 0) =
      applyWord (w (cell m j 0) ++ w (cell m j 1)) (special s b j.val) := by
    rw [apply_append,← H]; rfl
  apply encode s b w p r
  rw [sample_iff]
  change Check s b f gs v
  refine ⟨fun _ _ => rfl,?_,?_,?_,?_⟩
  · intro j a _
    simp only [link,Equal,Pattern.eval,v,play,p,second,send,secondTarget]
    rw [home,basic]
    simp only [w,assignment,on_base,on_cell,id_eq]
  · intro j
    rw [Y j 1 (by decide),Y j 3 (by decide)]
    simp [w,assignment,source]
  · intro j
    rw [H,Y j 1 (by decide)]
  · intro j
    have hj := ok j
    cases e : gs j <;>
      simp only [Equal,compare,Pattern.eval,Pattern.eval_lift,eval_spell,Y j 2 (by decide),
        Y j 1 (by decide),X,← apply_append]
    all_goals
      simp [w,assignment,source,e,left,right,result,Gate.Holds,
        ← Code.encode_append,← Code.encode_cons] at hj ⊢
    all_goals rw [hj]
    rfl

end JCA.PairWords
