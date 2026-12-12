import InvarGenT.Multi.Compact

/- Simultaneous pure lower bounds, or dually pure upper bounds. A
   comparison whose head has no hidden names is a final test. A head
   consisting of one hidden name contributes a term to its next update. -/
namespace InvarGenT.Lattice.Multi

namespace Direction
variable {p : Order}

def head : Direction → Edge p → Tree p
  | .low, e => e.right
  | .high, e => e.left

def body : Direction → Edge p → Tree p
  | .low, e => e.left
  | .high, e => e.right

theorem edge_iff (d : Direction) (v : Point p) (e : Edge p) :
    e.holds v.atBit v.env ↔ (v.val (d.body e) = d.bit → v.val (d.head e) = d.bit) := by
  change (v.val e.left → v.val e.right) ↔ _
  cases d with
  | low => rfl
  | high =>
    simp only [head,body,bit]
    cases v.val e.left <;> cases v.val e.right <;> decide

end Direction

namespace Task
variable {p : Order} (D : Task p)

/-- A hidden dependency may be inlined only if its visible names fit.
    In particular, all members of a cycle may share the same scope. -/
def Fits (x : Name) (t : Tree p) :=
  ∀ y ∈ t.reads, if y ∈ D.hidden then
    ∀ z ∈ D.available y, z ∈ D.available x else y ∈ D.available x

instance (x : Name) (t : Tree p) : Decidable (D.Fits x t) := by
  unfold Fits
  infer_instance

def Pure (d : Direction) := ∀ e ∈ D.goals,
  (∀ y ∈ (d.head e).reads, y ∉ D.hidden) ∨
  ∃ x ∈ D.hidden, d.head e = .name x ∧ D.Fits x (d.body e)

instance (d : Direction) : Decidable (D.Pure d) := by
  unfold Pure
  infer_instance

def sources (d : Direction) (x : Name) :=
  if x ∈ D.hidden then (D.goals.filter fun e => d.head e == Tree.name x).map d.body
  else []

theorem sources_iff (d : Direction) (x : Name) (t : Tree p) :
    t ∈ D.sources d x ↔ x ∈ D.hidden ∧ ∃ e ∈ D.goals, d.head e = .name x ∧ d.body e = t := by
  by_cases h : x ∈ D.hidden <;> simp [sources,h,and_assoc]

/-- Join the current candidate with all its incoming lower bounds.
    The high direction takes the meet with incoming upper bounds. -/
def advance (d : Direction) (t : Terms p) : Terms p :=
  fun x => Normal.chain (!d.bit) (t x :: (D.sources d x).map (D.subst t))

def rounds (d : Direction) : Nat → Terms p
  | 0 => extreme p d
  | i+1 => D.advance d (rounds d i)

def direct (d : Direction) := D.rounds d D.hidden.length

theorem subst_scope_on {t : Terms p} (x : Name) (s : Tree p)
    (sc : ∀ y ∈ s.reads, y ∈ D.hidden → (t y).InScope (D.available y))
    (fits : D.Fits x s) : (D.subst t s).InScope (D.available x) := by
  induction s with
  | name y =>
    have ok := fits y (.head _)
    by_cases m : y ∈ D.hidden
    · rw [subst,if_pos m]
      rw [if_pos m] at ok
      exact fun z mz => ok _ (sc _ (.head _) m _ mz)
    · rw [if_neg m] at ok
      simp [subst,m,Tree.InScope,Tree.reads,ok]
  | join l r ih jh | meet l r ih jh =>
    simp only [Fits,Tree.reads,List.forall_mem_append] at fits sc
    rw [subst,Tree.InScope,Tree.reads,List.forall_mem_append]
    exact ⟨ih sc.1 fits.1,jh sc.2 fits.2⟩
  | _ => simp [subst,Tree.InScope,Tree.reads]

theorem subst_scope {t : Terms p} (sc : D.Scoped t) (x : Name)
    (s : Tree p) (fits : D.Fits x s) : (D.subst t s).InScope (D.available x) :=
  D.subst_scope_on x s (fun y _ m => sc y m) fits

theorem advance_scope {d : Direction} {t : Terms p}
    (h : D.Pure d) (sc : D.Scoped t) : D.Scoped (D.advance d t) := by
  intro x hx
  rw [advance,Normal.chain_scope,List.forall_mem_cons,List.forall_mem_map]
  refine ⟨sc _ hx,fun s m => D.subst_scope sc _ _ ?_⟩
  obtain ⟨_,e,me,eq,rfl⟩ := (D.sources_iff ..).mp m
  rcases h e me with test | ⟨y,_,ey,fit⟩
  · rw [eq] at test
    exact (test _ (.head _) hx).elim
  · rw [eq] at ey
    cases ey
    exact fit

theorem direct_scope {d : Direction} (h : D.Pure d) : D.Scoped (D.direct d) := by
  unfold direct
  induction D.hidden.length with
  | zero => cases d <;> simp [rounds,extreme,Scoped,Tree.InScope,Tree.reads]
  | succ _ ih => exact D.advance_scope h ih

def fill (v : Point p) (t : Terms p) := D.write v (fun x => v.val (t x))

theorem eval_at (v : Point p) (t : Terms p) (s : Tree p) :
    v.val (D.subst t s) = (D.fill v t).val s :=
  D.eval_subst v.atBit v.env t s

theorem advance_iff (d : Direction) (v : Point p) (t : Terms p) (x : Name) :
    v.val (D.advance d t x) = d.bit ↔
      v.val (t x) = d.bit ∨ x ∈ D.hidden ∧ ∃ e ∈ D.goals,
        d.head e = .name x ∧ (D.fill v t).val (d.body e) = d.bit := by
  have diff (z : Bool) : z = d.bit ↔ ¬ z = !d.bit := by cases d <;> cases z <;> decide
  rw [diff,advance,Normal.chain_iff,List.forall_mem_cons,List.forall_mem_map]
  constructor
  · intro no
    by_cases hit : v.val (t x) = d.bit
    · exact .inl hit
    have miss := Classical.not_not.mp (mt (diff _).mpr hit)
    obtain ⟨s,mem⟩ := Classical.not_forall.mp fun h => no ⟨miss,h⟩
    obtain ⟨m,bit⟩ := Classical.not_imp.mp mem
    obtain ⟨hx,e,me,eq,rfl⟩ := (D.sources_iff ..).mp m
    exact .inr ⟨hx,e,me,eq,by rw [← D.eval_at]; exact (diff _).mpr bit⟩
  · rintro (hit | ⟨hx,e,me,eq,yes⟩) ⟨first,all⟩
    · exact (diff _).mp hit first
    · rw [← D.eval_at] at yes
      exact (diff _).mp yes (all _ ((D.sources_iff ..).mpr ⟨hx,e,me,eq,rfl⟩))

end Task
end InvarGenT.Lattice.Multi
