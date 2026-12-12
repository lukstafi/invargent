import JCA.PrimeCM.TapeCode

namespace JCA.PrimeCM.Tape
open Turing State

variable {Q : Type}

def directions : Binary.Cover Dir :=
  ⟨[.left,.stay,.right],by intro d; cases d <;> simp⟩

def tasks : Binary.Cover Task :=
  Binary.Cover.sum ⟨[false,true],by intro b; cases b <;> simp⟩ directions

def digits (n : Nat) : Binary.Cover (Digit n) :=
  ⟨List.finRange (n+2),fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def row (q : Q) (n : Nat) : List (State Q n) :=
  [carry q false,carry q true] ++ (digits n).items.flatMap fun i =>
    [pop q false i,pop q true i] ++
    (directions.items.flatMap fun d =>
      [push q d i,add q d i] ++ (digits n).items.map (pump q d i)) ++
    (tasks.items.flatMap fun task => [restore q task i,give q task i])

def states (qs : Binary.Cover Q) (n : Nat) : Binary.Cover (State Q n) where
  items := halt :: qs.items.flatMap (fun q => row q n)
  complete s := by
    cases s with
    | halt => exact .head _
    | carry q b =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨q,qs.complete q,?_⟩
      cases b <;> simp [row]
    | pop q b i =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨q,qs.complete q,List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i,(digits n).complete i,?_⟩)⟩
      cases b <;> simp
    | push q d i | add q d i =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨q,qs.complete q,List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i,(digits n).complete i,List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,directions.complete d,?_⟩))⟩)⟩
      simp
    | pump q d i j =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨q,qs.complete q,List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i,(digits n).complete i,List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,directions.complete d,?_⟩))⟩)⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨j,(digits n).complete j,rfl⟩)
    | restore q task i | give q task i =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨q,qs.complete q,List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i,(digits n).complete i,List.mem_append_right _
          (List.mem_flatMap.mpr ⟨task,tasks.complete task,?_⟩)⟩)⟩
      simp

end JCA.PrimeCM.Tape
