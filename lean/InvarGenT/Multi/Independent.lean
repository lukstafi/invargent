import InvarGenT.Multi.Blocker
import InvarGenT.Multi.DirectCorrect
import InvarGenT.Lattice.Conflicts

/- A second fast path. An output can occur on both sides, under
   arbitrary joins and meets, provided it has no sibling in that edge. -/
namespace InvarGenT.Lattice.Multi.Task
open Search
variable {p : Order} (D : Task p)

def Alone (x : Name) (e : Edge p) :=
  ∀ y ∈ e.left.reads ++ e.right.reads, y ∈ D.hidden → y = x

instance (x : Name) (e : Edge p) : Decidable (D.Alone x e) := by
  unfold Alone
  infer_instance

def focus (x : Name) := D.goals.filter (fun e => decide (D.Alone x e))

def Independent := ∀ e ∈ D.goals, ∃ x ∈ D.hidden, e ∈ D.focus x

/-- Edge equality is needed only for membership in the filtered goals.
    Use the predicate directly for the executable independence test. -/
def independent := D.goals.all fun e => D.hidden.any fun x => decide (D.Alone x e)

theorem independent_iff : D.independent ↔ D.Independent := by
  simp only [independent,Independent,List.all_eq_true,List.any_eq_true,
    focus,List.mem_filter,decide_eq_true_eq]
  exact forall_congr' fun _ => forall_congr' fun m => exists_congr fun _ =>
    and_congr_right fun _ => (and_iff_right m).symm

def separate : Terms p := fun x => candidate D.pre (D.focus x) x (D.available x)

theorem separate_scoped : D.Scoped D.separate := fun _ _ => dnf_scope _ _

variable {D} {x : Name} {e : Edge p}

theorem edge_alone (hx : x ∈ D.hidden) (h : D.Alone x e) (v : Point p) (t : Terms p) :
    e.holds (D.fill v t).atBit (D.fill v t).env ↔
      e.holds (v.put x (v.val (t x))).atBit (v.put x (v.val (t x))).env := by
  have same : Point.Same (e.left.reads ++ e.right.reads)
      (D.fill v t) (v.put x (v.val (t x))) := by
    refine ⟨rfl,fun y m => ?_⟩
    by_cases mem : y ∈ D.hidden
    · have eq := h y m mem
      simp [fill,write,Point.put,hx,eq]
    · have ne : y ≠ x := fun eq => mem (eq ▸ hx)
      simp only [fill,write,Point.put,if_neg mem,if_neg ne]
  change ((D.fill v t).val e.left → (D.fill v t).val e.right) ↔
      ((v.put x (v.val (t x))).val e.left → (v.put x (v.val (t x))).val e.right)
  rw [same.agree e.left (fun _ m => List.mem_append_left _ m),
    same.agree e.right (fun _ m => List.mem_append_right _ m)]

theorem focus_forward {t : Terms p} (ok : D.Local t) (hx : x ∈ D.hidden) :
    Search.Local D.pre (D.focus x) x (t x) := by
  intro v pre e m
  obtain ⟨me,alone⟩ := List.mem_filter.mp m
  exact (edge_alone hx (of_decide_eq_true alone) v t).mp (ok v pre _ me)

theorem focus_backward {t : Terms p} (h : D.Independent)
    (all : ∀ x ∈ D.hidden, Search.Local D.pre (D.focus x) x (t x)) : D.Local t := by
  intro v pre e m
  obtain ⟨x,hx,mx⟩ := h e m
  have alone : D.Alone x e := of_decide_eq_true (List.mem_filter.mp mx).2
  exact (edge_alone hx alone v t).mpr (all _ hx v pre _ mx)

theorem separate_iff (h : D.Independent) (r : Reading) :
    D.validate r D.separate ↔ D.Solvable r := by
  rw [validate_iff]
  constructor
  · exact fun ok => ⟨_,D.separate_scoped,ok⟩
  · rintro ⟨t,sc,ok⟩
    by_cases live : r.Live D.pre
    · apply (D.local_iff live _).mp
      exact focus_backward h fun x hx =>
        enough (sc x hx) (focus_forward ((D.local_iff live _).mpr ok) hx)
    · exact D.vacuous live _

/-- Two points suffice no matter how many outputs are present, or how
    many observable cells they have. The result includes mixed bounds. -/
theorem pair_blocker {r : Reading} (h : D.Independent) (bad : ¬D.Solvable r) :
    ∃ u v : Point p, D.Blocker [u,v] := by
  have live := ((D.refuted_iff r).mp bad).1
  have fail : ¬∀ x ∈ D.hidden, Search.Local D.pre (D.focus x) x (D.separate x) := fun ok =>
    bad ⟨_,D.separate_scoped,(D.local_iff live _).mp (focus_backward h ok)⟩
  obtain ⟨x,miss⟩ := Classical.not_forall.mp fail
  obtain ⟨hx,no⟩ := Classical.not_imp.mp miss
  obtain ⟨v,miss⟩ := Classical.not_forall.mp no
  obtain ⟨pre,reject⟩ := Classical.not_imp.mp miss
  have on : v.val (D.separate x) := by
    cases bit : v.val (D.separate x) with
    | true => rfl
    | false =>
      rw [bit] at reject
      have found := Search.representative D.pre (D.focus x) x (D.available x) v
        ((forced_iff ..).mpr ⟨pre,reject⟩)
      exact bit.symm.trans ((dnf_iff ..).mpr found)
  obtain ⟨u,m,above⟩ := (dnf_iff ..).mp on
  obtain ⟨ok,need⟩ := (forced_iff ..).mp (List.mem_filter.mp m).2
  refine ⟨u,v,by simp [ok,pre],?_⟩
  rintro ⟨t,sc,pass⟩
  have localAt (w : Point p) (mw : w ∈ [u,v]) :
      (w.put x (w.val (t x))).satisfies (D.focus x) := by
    intro e me
    obtain ⟨mg,alone⟩ := List.mem_filter.mp me
    exact (edge_alone hx (of_decide_eq_true alone) w t).mp (pass _ mw _ mg)
  have yes : u.val (t x) := by
    cases bit : u.val (t x) with
    | true => rfl
    | false => exact (need (by simpa only [bit] using localAt u (.head _))).elim
  rw [on] at reject
  exact reject (by simpa only [Point.up above (sc _ hx) yes] using localAt v (.tail _ (.head _)))

end InvarGenT.Lattice.Multi.Task
