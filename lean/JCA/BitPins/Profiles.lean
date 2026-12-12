import JCA.BitPins.Exact

namespace JCA.BitPins.Profiles
open Partition (nd_map constant_sum)
variable {X : Type} {k : Nat}

def prepend (a : X) (tail : Fin k → X) : Fin (k+1) → X := Fin.cases a tail

def vectors (xs : List X) : (n : Nat) → List (Fin n → X)
  | 0 => [fun i => nomatch i]
  | n+1 => xs.flatMap fun x => (vectors xs n).map (prepend x)

theorem count (xs : List X) (n : Nat) : (vectors xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors,List.length_flatMap,Nat.pow_succ]
    simp only [List.length_map,ih,constant_sum]
    exact Nat.mul_comm _ _

theorem inside {xs : List X} {v : Fin k → X} : v ∈ vectors xs k ↔ ∀ i, v i ∈ xs := by
  induction k with
  | zero =>
    have eq : v = fun i => nomatch i := funext fun i => nomatch i
    exact ⟨fun _ i => (nomatch i),fun _ => List.mem_singleton.mpr eq⟩
  | succ n ih =>
    rw [vectors,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,m⟩
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp m
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · simpa [prepend] using ih.mp ht j
    · intro h
      refine ⟨v 0,h 0,List.mem_map.mpr ⟨fun i => v i.succ,ih.mpr (fun i => h _),?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [prepend]

private theorem distinct_blocks (xs : List X) (vs : List (Fin k → X))
    (nd : xs.Nodup) (dv : vs.Nodup) :
    (xs.flatMap fun x => vs.map (prepend x)).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨nd_map dv ?_,ih tail,?_⟩
    · intro u v eq
      funext i
      simpa [prepend] using congrFun eq i.succ
    · intro u hu v hv eq
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,hb,m⟩ := List.mem_flatMap.mp hv
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
      have same : a = b := congrFun eq 0
      exact fresh (same ▸ hb)

theorem distinct {xs : List X} (nd : xs.Nodup) (n : Nat) : (vectors xs n).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih => exact distinct_blocks _ _ nd ih

end JCA.BitPins.Profiles
