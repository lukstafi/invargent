import JCA.Maximal.Prune

namespace JCA.Maximal.Search
open Pattern

/-- Choices made while traversing a tuple share an append-only list of
    previously used names. -/
abbrev Choices (T A : Type) := List T → List (A × List T)

variable {T A : Type} {n : Nat}

def product : (n : Nat) → (Fin n → Choices T A) → Choices T (Fin n → A)
  | 0, _, xs => [(Fin.elim0,xs)]
  | n+1, choices, xs =>
    (choices 0 xs).flatMap fun (a,ys) =>
      (product n (fun i => choices i.succ) ys).map fun (rest,zs) => (Fin.cases a rest,zs)

theorem product_sound (cs : Fin n → Choices T A) (ok : Fin n → A → List T → Prop)
    (step : ∀ i xs a ys, (a,ys) ∈ cs i xs → xs <+: ys ∧ ok i a ys)
    (keep : ∀ i a ys zs, ys <+: zs → ok i a ys → ok i a zs)
    {xs ys f} (mem : (f,ys) ∈ product n cs xs) : xs <+: ys ∧ ∀ i, ok i (f i) ys := by
  induction n generalizing xs ys with
  | zero =>
    rw [product] at mem
    cases List.mem_singleton.mp mem
    exact ⟨List.prefix_refl _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [product] at mem
    obtain ⟨⟨a,zs⟩,m,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨rest,ts⟩,t,eq⟩ := List.mem_map.mp h
    cases eq
    obtain ⟨xz,ha⟩ := step 0 xs a zs m
    obtain ⟨zt,hr⟩ := ih (fun i => cs i.succ) (fun i => ok i.succ)
      (fun i => step i.succ) (fun i => keep i.succ) t
    refine ⟨xz.trans zt,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact keep 0 a _ _ zt ha
    | succ j => exact hr j

variable {S X Y : Type} {rank : S → Nat}

def rename [DecidableEq X] (xs : List X) (p : Pattern rank X) :=
  p.sub (fun x => hole (xs.idxOf x))

def Seen (xs : List X) (p : Pattern rank X) := ∀ x, occurs x p → x ∈ xs

theorem rename_stable [DecidableEq X] {p : Pattern rank X} {xs ys : List X}
    (ext : xs <+: ys) (seen : Seen xs p) : rename xs p = rename ys p := by
  obtain ⟨zs,rfl⟩ := ext
  apply congr_sub
  intro x h
  rw [List.idxOf_append,if_pos (seen x h)]

theorem product_complete [DecidableEq X] (σ : X → Pattern rank Y)
    (cs : Fin n → Choices (Pattern rank Y) (Pattern rank Nat))
    (ps : Fin n → Pattern rank X)
    (step : ∀ i xs, ∃ ys, xs <+: ys ∧ Seen ys (ps i) ∧
      (rename ys (ps i),ys.map σ) ∈ cs i (xs.map σ)) (xs : List X) :
    ∃ ys, xs <+: ys ∧ (∀ i, Seen ys (ps i)) ∧
      ((fun i => rename ys (ps i)),ys.map σ) ∈ product n cs (xs.map σ) := by
  induction n generalizing xs with
  | zero =>
    refine ⟨xs,List.prefix_refl _,fun i => Fin.elim0 i,?_⟩
    rw [product,List.mem_singleton]
    exact Prod.ext (funext fun i => Fin.elim0 i) rfl
  | succ n ih =>
    obtain ⟨ys,xy,sy,my⟩ := step 0 xs
    obtain ⟨zs,yz,sz,mz⟩ := ih (fun i => cs i.succ) (fun i => ps i.succ)
      (fun i => step i.succ) ys
    refine ⟨zs,xy.trans yz,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact fun x h => yz.subset (sy x h)
      | succ j => exact sz j
    · rw [product]
      refine List.mem_flatMap.mpr ⟨_,my,List.mem_map.mpr ⟨_,mz,?_⟩⟩
      refine Prod.ext ?_ rfl
      funext i
      cases i using Fin.cases with
      | zero => exact rename_stable yz sy
      | succ j => rfl

end JCA.Maximal.Search
