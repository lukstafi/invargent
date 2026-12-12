import JCA.Offsets.Rows

namespace JCA.Offsets
open Words Pattern Wire
variable {S : Type} {rank : S → Nat} {n : Nat} (s : Signature rank)
    (a b : Fin n → Nat)

def value (l) := applyWord (power s l) s.base

theorem add (x y : Nat) : applyWord (power s x) (value s y) = value s (x+y) := by
  rw [value,← apply_append,value,power,power,power,Direct.Doubling.replicate]

theorem size (x) : (value s x).nodes = x + 1 := by
  simp [value,power,Tandem.Growth.nodes,base_size,Nat.add_comm]

/-- Only the marker and its copy share a parameter. H and Y occur
    just in the sample, so each can have a ground value. -/
def model : Wire n → Pattern rank (Fin n × Port n)
  | z i => lift (value s (a i))
  | h i => lift (value s (b i))
  | y i => lift (value s (a i + b i))
  | .marker i j => hole (i,j)
  | copy i j => spell (power s (a i)) (hole (i,j))

def play (v : Fin n × Port n → Tree rank) (c : Wire n) := (model s a b c).eval v

def small := play s a b (fun _ => s.base)
def large := play s a b (fun p => value s (tag p.1 p.2 + b p.1))

theorem ready : Holds (meet rank n) (small s a b) := by
  rw [meet_iff]
  simp [small,play,model,value,Pattern.eval]

theorem grown : Holds (up s n) (large s a b) ∧ Holds (down s n) (large s a b) := by
  rw [up_iff,down_iff]
  simp only [large,play,model,Pattern.eval,eval_lift,eval_spell,add]
  exact ⟨fun _ _ => trivial,fun _ _ => congrArg (value s) (by omega)⟩

theorem forced {v} (val : inst (model s a b) v) (ok : Holds (meet rank n) v) :
    v = small s a b := by
  obtain ⟨θ,hv⟩ := val
  have eq : θ = fun _ => s.base := by
    funext p
    obtain ⟨i,j⟩ := p
    have Y := (meet_iff v).mp ok i j
    simp only [hv,model,eval_lift,eval_spell,Pattern.eval,value] at Y
    exact left_cancel _ Y
  subst θ
  exact funext hv

theorem encode {sample low : Clause rank n} (lo : Holds low (small s a b))
    (ex : Holds sample (large s a b)) : HasAnswer (pre s sample) (post s low) := by
  refine ⟨_,graph (wires n) (model s a b),?_⟩
  rw [(graph_presents listed _).eq]
  have point (v) : inst (model s a b) (play s a b v) := ⟨v,fun _ => rfl⟩
  intro row
  cases row with
  | false =>
    refine ⟨⟨_,point (fun _ => s.base),ready s a b⟩,fun v val ok => ?_⟩
    rw [forced s a b val ok]
    exact (both ..).mpr ⟨(pins_iff ..).mpr fun _ _ => rfl,lo⟩
  | true =>
    exact ⟨⟨_,point _,(both ..).mpr ⟨(both ..).mpr (grown s a b),ex⟩⟩,by simp [post,Holds]⟩

end JCA.Offsets
