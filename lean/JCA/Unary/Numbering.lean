import JCA.Unary.Coordinates
import JCA.Unary.Gates

namespace JCA.Unary.CNF
open JCA.Words JCA.Words.ThreeSAT
variable {V : Type}

def keys (c : Clause V) := [c.1.1,c.2.1.1,c.2.2.1]

def names (cs : Formula V) := cs.flatMap keys

theorem name_count (cs : Formula V) : (names cs).length = 3 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [show names (c :: cs) = keys c ++ names cs from List.flatMap_cons,
      List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

theorem present {cs : Formula V} {c} (h : c ∈ cs) :
    c.1.1 ∈ names cs ∧ c.2.1.1 ∈ names cs ∧ c.2.2.1 ∈ names cs := by
  have inside (v : V) (m : v ∈ keys c) : v ∈ names cs := List.mem_flatMap.mpr ⟨_,h,m⟩
  exact ⟨inside _ (.head _),inside _ (.tail _ (.head _)),inside _ (.tail _ (.tail _ (.head _)))⟩

def rename {W : Type} (f : V → W) (c : Clause V) : Clause W :=
  ((f c.1.1,c.1.2),(f c.2.1.1,c.2.1.2),(f c.2.2.1,c.2.2.2))

theorem renamed {W : Type} (f : V → W) (v : W → Bool) (cs : Formula V) :
    Models v (cs.map (rename f)) ↔ Models (fun x => v (f x)) cs := by
  constructor
  · exact fun h _ m => h _ (List.mem_map_of_mem m)
  · intro h c m
    obtain ⟨d,k,rfl⟩ := List.mem_map.mp m
    exact h d k

variable [DecidableEq V]

/-- Index by the first occurrence in the list of literal positions. -/
def numbered (cs : Formula V) := cs.map (rename (names cs).idxOf)

def restore (cs : Formula V) (v : Nat → Bool) := fun x => v ((names cs).idxOf x)

theorem restore_model {cs : Formula V} {v : Nat → Bool}
    (h : Models v (numbered cs)) : Models (restore cs v) cs :=
  (renamed (names cs).idxOf v cs).mp h

def numberModel (cs : Formula V) (v : V → Bool) : Nat → Bool :=
  fun i => ((names cs)[i]?.map v).getD false

theorem number_model {cs : Formula V} {v : V → Bool}
    (h : Models v cs) : Models (numberModel cs v) (numbered cs) := by
  intro d m
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b,e⟩ := present mem
  simpa only [numberModel,rename,SatAt,TrueAt,get_index a,get_index b,get_index e,
    Option.map_some,Option.getD_some] using h c mem

theorem numbered_iff (cs : Formula V) : ThreeSAT.Sat (numbered cs) ↔ ThreeSAT.Sat cs :=
  ⟨fun ⟨v,h⟩ => ⟨_,restore_model (v := v) h⟩,fun ⟨v,h⟩ => ⟨_,number_model (v := v) h⟩⟩

def Within (N : Nat) (cs : Formula Nat) :=
  ∀ c ∈ cs, c.1.1 < N ∧ c.2.1.1 < N ∧ c.2.2.1 < N

theorem numbered_bound (cs : Formula V) : Within (3 * cs.length) (numbered cs) := by
  intro d m
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b,e⟩ := present mem
  rw [← name_count]
  exact ⟨List.idxOf_lt_length a,List.idxOf_lt_length b,List.idxOf_lt_length e⟩

end JCA.Unary.CNF
