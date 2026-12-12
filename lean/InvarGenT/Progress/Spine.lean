import InvarGenT.Progress.Lists

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

def pair (head tail : Address) : Fin cons.ctor.arity → Address :=
  Fin.cases head (Fin.cases tail Fin.elim0)

/-- Reading a list stores its actual head addresses. Only the tail
    links need to be followed, so the proof also covers aliased heads. -/
inductive Spine : Address → List Address → Prop where
  | nil {v} : machine.heap v = .block nil.ctor Fin.elim0 → Spine v []
  | cons {v h t xs} :
      machine.heap v = .block cons.ctor (pair h t) → Spine t xs → Spine v (h::xs)

def prepend (h t : Address) := machine.block cons.ctor (pair h t)
def join (xs : List Address) (v : Address) := xs.foldr prepend v

theorem Spine.joined {v ys} (tail : Spine v ys) (xs : List Address) :
    Spine (join xs v) (xs ++ ys) := by
  induction xs with
  | nil => exact tail
  | cons h _ ih => exact .cons (mem.block _ _ cons_ok) ih

def endOfList := machine.block nil.ctor Fin.elim0

def encode (xs : List Int) := join (xs.map machine.integer) endOfList

theorem encode_spine (xs) : Spine (encode xs) (xs.map machine.integer) := by
  have last : Spine endOfList [] := .nil (mem.block _ _ nil_ok)
  simpa only [List.append_nil] using last.joined (xs.map machine.integer)

theorem encode_typed (xs : List Int) :
    Has (invariant [0]) noExternals machine.heap (encode xs) (listTy xs) := by
  induction xs with
  | nil =>
    apply Has.close
    change Frame _ _ _ (machine.heap endOfList) _
    rw [endOfList,mem.block _ _ nil_ok]
    exact .block (k := nil.ctor) (fields := Fin.elim0) (0 : Int) (fun _ => (0 : Int))
      ⟨rfl,by simp [nil,allHold]⟩ (fun i => Fin.elim0 i)
  | cons x xs ih =>
    apply Has.close
    change Frame _ _ _ (machine.heap (prepend (machine.integer x) (encode xs))) _
    rw [prepend,mem.block _ _ cons_ok]
    let σ : Val := fun i => if i = 2 then xs.length else x
    refine .block (k := cons.ctor) (Int.ofNat (xs.length+1)) σ ⟨rfl,?_⟩ ?_
    · change allHold σ [.le (num 0) k]
      intro a m
      obtain rfl := List.mem_singleton.mp m
      exact Int.ofNat_nonneg _
    · intro i
      have : i.val < 2 := i.isLt
      by_cases z : i.val = 0
      · have eq : i = ⟨0,by decide⟩ := Fin.ext z
        subst i
        exact .close (.integer x)
      · have eq : i = ⟨1,by decide⟩ := Fin.ext (by simp; omega)
        subst i
        exact ih

theorem pair_eq (fields : Fin cons.ctor.arity → Address) :
    pair (fields ⟨0,by decide⟩) (fields ⟨1,by decide⟩) = fields := by
  funext i
  have : i.val < 2 := i.isLt
  by_cases z : i.val = 0
  · have eq : i = ⟨0,by decide⟩ := Fin.ext z
    subst i; rfl
  · have eq : i = ⟨1,by decide⟩ := Fin.ext (by simp; omega)
    subst i; rfl

end InvarGenT.Progress.Lists

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

/-- A typed list cannot have a cyclic tail, even though other data in
    this same semantic model may be cyclic. -/
theorem spine_of_nat (n : Nat) {v} (value : Has (invariant [0]) noExternals machine.heap v
    (.data 0 [] [↑n])) : ∃ xs, Spine v xs ∧ xs.length = n := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    have h := value.observe
    generalize eq : machine.heap v = node at h
    generalize ht : Ty.data 0 [] [↑n] = t at h
    cases h with
    | @block k fields i σ guard typed =>
      rcases (known k).mp (mem.known _ _ _ eq) with rfl|rfl
      · change Ty.data 0 [] [↑n] = Ty.data 0 [] [i] at ht
        have same := (List.cons.inj (Ty.data.inj ht).2.2).1
        have zero : (0 : Int) = i := guard.1
        have nilFields : fields = Fin.elim0 := funext fun x => Fin.elim0 x
        rw [nilFields] at eq
        exact ⟨[],.nil eq,by simp; omega⟩
      · change Ty.data 0 [] [↑n] = Ty.data 0 [] [i] at ht
        have same := (List.cons.inj (Ty.data.inj ht).2.2).1
        have next : σ 2 + 1 = i := guard.1
        have pos : 0 ≤ σ 2 := guard.2 _ (.head _)
        have tail : Has (invariant [0]) noExternals machine.heap (fields ⟨1,by decide⟩)
            (.data 0 [] [σ 2]) := typed _
        have len : σ 2 = ↑(σ 2).toNat := by omega
        rw [len] at tail
        obtain ⟨xs,spine,hx⟩ := ih (σ 2).toNat (by omega) tail
        rw [← pair_eq fields] at eq
        exact ⟨_,.cons eq spine,by simp; omega⟩
    | _ => contradiction

theorem spine_of {n : Int} {v} (value : Has (invariant [0]) noExternals machine.heap v
    (.data 0 [] [n])) : ∃ xs, Spine v xs ∧ (xs.length : Int) = n := by
  have nn : 0 ≤ n := services.accurate _ _ value (.head _)
  have nat : (n.toNat : Int) = n := by omega
  obtain ⟨xs,read,len⟩ := spine_of_nat n.toNat (v := v) (by rwa [nat])
  exact ⟨xs,read,by rwa [len]⟩

end InvarGenT.Progress.Lists
