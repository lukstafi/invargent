import JCA.LocalSlots.Labels
import JCA.LocalSlots.Dickson

namespace JCA.LocalSlots

variable {I X Y : Type} [DecidableEq I]

def fiber (xs : List X) (f : X → I) (i : I) := xs.filter (fun x => decide (f x = i))
def count (xs : List X) (f : X → I) (i : I) := (fiber xs f i).length

theorem member {xs : List X} {f : X → I} {i : I} {x : X} :
    x ∈ fiber xs f i ↔ x ∈ xs ∧ f x = i := by simp [fiber]

theorem missing (xs : List X) (f : X → I) (i : I) :
    count xs f i = 0 ↔ i ∉ xs.map f := by
  simp [count,fiber,List.filter_eq_nil_iff]

def Below (xs : List X) (f : X → I) (ys : List Y) (g : Y → I) :=
  ∀ i, More (count xs f i) (count ys g i)

def fits (xs : List X) (f : X → I) (ys : List Y) (g : Y → I) :=
  (xs.map f ++ ys.map g).all fun i =>
    decide (count xs f i ≤ count ys g i) &&
    decide (count xs f i = 0 → count ys g i = 0)

theorem fits_iff (xs : List X) (f : X → I) (ys : List Y) (g : Y → I) :
    fits xs f ys g = true ↔ Below xs f ys g := by
  simp only [fits,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,fun h i _ => h i⟩
  intro h i
  by_cases e : i ∈ xs.map f ++ ys.map g
  · exact h i e
  rw [List.mem_append,not_or] at e
  rw [More,(missing _ _ _).mpr e.1,(missing _ _ _).mpr e.2]
  exact ⟨Nat.le_refl _,fun _ => rfl⟩

theorem below_map {xs : List X} {ys : List Y} {f : X → I} {g : Y → I} {Z : Type}
    (k : X → Z) (z : Z → I) (eq : ∀ x, z (k x) = f x) :
    Below (xs.map k) z ys g ↔ Below xs f ys g := by
  simp only [Below,More,count,fiber,List.filter_map,List.length_map,Function.comp_def,eq]

theorem first_in {xs : List X} {x : X} (d : X) (mem : x ∈ xs) : xs.headD d ∈ xs := by
  cases xs with
  | nil => cases mem
  | cons => exact .head _

/-- Take the requested position when it exists. Otherwise reuse the
    first element, preserving its links to all the other positions. -/
def reuse (xs : List X) (i : Nat) (d : X) := xs[i]?.getD (xs.headD d)

theorem reuse_in {xs : List X} (i : Nat) (d : X) (h : 0 < xs.length) : reuse xs i d ∈ xs := by
  unfold reuse
  cases e : xs[i]? with
  | some x => exact List.mem_of_getElem? e
  | none => exact first_in d (List.getElem_mem h)

theorem reuse_at {xs : List X} (i : Nat) (d : X) {x : X}
    (e : xs[i]? = some x) : reuse xs i d = x := by rw [reuse,e]; rfl

variable [DecidableEq Y]

omit [DecidableEq Y] in
private theorem unique {ys : List Y} (nd : ys.Nodup) (h : Y → Bool) :
    (ys.filter h).Nodup := nd.sublist (List.filter_sublist)

theorem recovers {ys : List Y} (nd : ys.Nodup) (g : Y → I)
    {i : I} {j : Nat} (h : j < count ys g i) :
    ∃ y ∈ ys, g y = i ∧ (fiber ys g (g y)).idxOf y = j := by
  let zs := fiber ys g i
  let y := zs[j]
  have m : y ∈ zs := List.getElem_mem h
  obtain ⟨mem,eq⟩ := member.mp m
  refine ⟨y,mem,eq,?_⟩
  rw [eq]
  have e := lookup _ _ m
  obtain ⟨lt,f⟩ := List.getElem?_eq_some_iff.mp e
  have different := List.pairwise_iff_getElem.mp (show zs.Nodup from unique nd _)
  rcases Nat.lt_trichotomy (zs.idxOf y) j with l|r|l
  · exact (different _ _ lt h l f).elim
  · exact r
  · exact (different _ _ h lt l f.symm).elim

end JCA.LocalSlots
