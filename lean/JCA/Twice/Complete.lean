import JCA.Twice.Fill

namespace JCA.Twice.Table
open Words PairWords
variable {A S : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (t : Table A m k) (σ : Fin m → List A)
    (r : Group m k → Tree rank)

def terms := assignment s b f t.gates σ

def holes := fill s b t (terms s b f t σ) r

theorem data_eval (ok : t.Solves σ) (i u) :
    (data s b f t i u).eval (holes s b f t σ r) =
      applyWord (terms s b f t σ (base k i)) (targets s b t.gates r (base k i) u) := by
  unfold data
  split
  · split
    · rename_i w eq
      rw [Pattern.eval_lift,basic]
      simp [terms,assignment,ok.constants i w eq]
    · simp [holes,fill,Pattern.eval]
  · simp [holes,fill,Pattern.eval]

def Input (j : Fin k) := next s.g (next s.g (r (cell m j 0))) =
  applyWord (terms s b f t σ (cell m j 1)) (special s b j.val)

theorem role_eval (ok : t.Solves σ) (j : Fin k) (start : Input s b f t σ r j) (a u) :
    (role s t j a u).eval (holes s b f t σ r) =
      applyWord (terms s b f t σ (cell m j a)) (targets s b t.gates r (cell m j a) u) := by
  unfold role
  split
  · rename_i h
    subst u
    rw [sends_copy]
    simp [holes,fill,home,terms,assignment,Pattern.eval]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [other _ _ _ _ _ (by decide)]
    simpa only [fields,eval_step,Pattern.eval,holes,fill,found] using start
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp only [holes,fill,Pattern.eval,found,first]
    rw [other _ _ _ _ _ (by decide),show _ = _ from start,← apply_append]
    have prod := ok.products j
    simp [terms,assignment,gates,source,left,right,result,Gate.Holds,
      ← Code.encode_append] at prod ⊢
    rw [prod]
  simp [holes,fill,Pattern.eval]

theorem complete (ok : t.Solves σ) : Example s b (pattern s b f t) := by
  obtain ⟨a,h⟩ := Classical.skolem.mp (supply s b f t.gates σ)
  let r := blocks (fun _ : Fin m => s.base) (fun j _ => a j)
  have ready (j) : Input s b f t σ r j := by simp only [Input,r,on_cell,h,terms]
  apply of_play s b (terms s b f t σ) (sends s b t r) r
  refine ⟨holes s b f t σ r,fun x => ?_⟩
  cases x with
  | z | rest => simp [pattern,holes,fill,play,Pattern.eval]
  | h i p =>
    rw [pattern,atTop,holes,filled]
    rfl
  | y i p =>
    rcases cases_group i with ⟨d,rfl⟩|⟨j,a,rfl⟩
    · rw [pattern,output,on_base,data_eval _ _ _ _ _ _ ok]; rfl
    · rw [pattern,output,on_cell,role_eval _ _ _ _ _ _ ok j (ready j)]; rfl

end JCA.Twice.Table
