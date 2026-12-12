import JCA.Constants.Inclusion
import JCA.Constants.Enumerate

namespace JCA.Constants
open Pattern

variable {X S : Type} {rank : S → Nat} {n : Nat}

theorem nodup_ofFn {f : Fin n → X} (inj : ∀ i j, f i = f j → i = j) :
    (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    refine ⟨?_,ih (fun i j eq => Fin.succ_inj.mp (inj _ _ eq))⟩
    intro mem
    obtain ⟨i,hit⟩ := List.mem_ofFn.mp mem
    exact Fin.succ_ne_zero i (inj _ _ hit)

theorem distinct_joins {xs : List X} {fs : List (Fin n → X)} (hx : xs.Nodup) (hf : fs.Nodup) :
    (xs.flatMap fun x => fs.map (fun f => Fin.cases (motive := fun _ => X) x f)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨List.pairwise_map.mpr ?_,ih tail,?_⟩
    · refine List.Pairwise.imp ?_ hf
      intro f g ne eq
      exact ne (funext fun i => by simpa using congrFun eq i.succ)
    · intro f mem g present same
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
      obtain ⟨y,hy,v⟩ := List.mem_flatMap.mp present
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp v
      have eq : x = y := by simpa using congrFun same 0
      exact absent (eq ▸ hy)

theorem distinct_tuples (a : Fin n → List X) (h : ∀ i, (a i).Nodup) :
    (Decision.tuples n a).Nodup := by
  induction n with
  | zero => simp [Decision.tuples]
  | succ n ih =>
    rw [Decision.tuples]
    exact distinct_joins (h 0) (ih _ fun i => h i.succ)

variable (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U] (unique : letters.Nodup)

include unique

theorem distinct_choices (i : Fin n) : (choices only letters U i).Nodup := by
  rw [choices]
  split
  · simp
  rw [List.Nodup,List.pairwise_append]
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · have h : (origins i).Nodup := nodup_ofFn
      (fun _ _ eq => Fin.ext (congrArg (@Fin.val n) eq))
    exact List.Pairwise.imp (fun ne eq => ne (hole.inj eq)) h
  · refine List.Pairwise.imp ?_ unique
    intro s t ne eq
    have same := congrArg (eval (fun _ => atom s (only s))) eq
    simp only [eval_lift] at same
    exact ne (atom_inj same)
  · intro p hp q hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    intro bad
    contradiction

theorem distinct_pool : (pool only letters U).Nodup :=
  List.Pairwise.filter _ (distinct_tuples _ (distinct_choices only letters U unique))

/-- Even after existential projection, distinct entries in the pool
    cannot represent the same relation. -/
theorem distinct_relations (full : ∀ s, s ∈ letters) (A : Alphabet rank) :
    ((pool only letters U).map inst).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (distinct_pool only letters U unique)
  intro P Q p q ne eq
  exact ne ((extensional only A ((mem_pool _ _ _ full _).mp p)
    ((mem_pool _ _ _ full _).mp q)).mp eq)

end JCA.Constants
