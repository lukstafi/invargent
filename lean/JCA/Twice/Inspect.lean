import JCA.Twice.Partners

namespace JCA.Twice.Table
open Words PairWords Pattern Wire
variable {A S : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat) (t : Table A m k)
    (θ : Address → Tree rank)

def draw (i : Group m k) := θ (.marker i.val 0)

theorem atTop (i : Group m k) (p : Nat) :
    (top s b t i p).eval θ = targets s b t.gates (draw θ) i p := by
  rw [top,targets]
  split
  · rename_i e
    have eq : p = 0 := by
      rcases cases_group i with ⟨x,rfl⟩ | ⟨j,r,rfl⟩ <;> simp [desc] at e
      split at e
      · assumption
      · split at e <;> contradiction
    subst p
    rw [e]; rfl
  · rename_i _ e; rw [e]; exact eval_lift _ _

def witness (x) := (pattern s b f t x).eval θ

theorem base_port (d : Fin m) (i : Group m k) :
    witness s b f t θ (Wire.y (base k d) (send _ i)) = θ (.output (base k d).val i.val) := by
  simp [witness,pattern,output,send,data,Nat.ne_of_lt i.isLt,Pattern.eval]

theorem gate_port (j : Fin k) (r) :
    witness s b f t θ (Wire.y (cell m j r) (second _)) =
      θ (.output (home t.gates j r).val (cell m j r).val) := by
  simp [witness,pattern,output,second,role,Pattern.eval]

theorem protocol : Protocol s b f t.gates (witness s b f t θ) (draw θ) := by
  refine ⟨fun i p => atTop s b t θ i p.val,?_,?_,?_,?_⟩
  · intro j r _
    simp only [Equal,link,Pattern.eval,gate_port,home,base_port]
  · intro j
    right
    simp [witness,pattern,output,role]
  · intro j
    simp [witness,pattern,output,role,top,desc]
  · intro j
    simp [witness,pattern,output,role,Equal,PairWords.compare,gates,Pattern.eval]

theorem literal_at (i : Fin m) {w} (mark : t.literal i = some w) :
    witness s b f t θ (Wire.y (base k i) (Twice.port _)) =
      applyWord (Code.encode s b f w) (fixed s b (base k i) (extent m k)) := by
  simp [witness,pattern,output,Twice.port,data,mark]

end JCA.Twice.Table
