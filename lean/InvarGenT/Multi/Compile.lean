import InvarGenT.Multi.Representation
import InvarGenT.Multi.Propagation

namespace InvarGenT.Lattice.Multi

variable {p : Order}

/-- Implications between the observations of a single output. -/
def link (a b : Cell p) : Rule (Cell p) := ⟨.bit a,.bit b⟩

def links (xs : List (Cell p)) : List (Rule (Cell p)) :=
  xs.flatMap fun a =>
    (xs.filter (fun b => decide (a.Below b ∧ a ≠ b))).map (link a)

theorem mem_links (xs : List (Cell p)) (r : Rule (Cell p)) :
    r ∈ links xs ↔ ∃ a ∈ xs, ∃ b ∈ xs, a.Below b ∧ a ≠ b ∧ link a b = r := by
  simp [links,List.mem_flatMap,and_assoc]

namespace Task
variable (D : Task p)

/-- Evaluate the known inputs, leaving just observable output bits. -/
def translate (v : Point p) : Tree p → Circuit (Cell p)
  | .name x => if x ∈ D.hidden then .bit (D.cell x v) else .lit (v.env x)
  | .gen i => .lit (v.w.val.getMsbD i)
  | .top => .lit true
  | .bot => .lit false
  | .meet l r => .both (translate v l) (translate v r)
  | .join l r => .either (translate v l) (translate v r)

theorem translation (v : Point p) (t : Tree p) (f : Table p) :
    (D.translate v t).read f = (D.write v (fun x => f (D.cell x v))).val t := by
  induction t with
  | name x =>
    by_cases h : x ∈ D.hidden <;> simp [translate,write,h,Point.val,Circuit.read,Tree.eval]
  | meet l r ih jh | join l r ih jh =>
    rw [translate,Circuit.read,ih,jh]
    rfl
  | _ => rfl

theorem support {v : Point p} (m : v ∈ D.rows) {t : Tree p}
    (visible : ∀ x ∈ t.reads, x ∈ Point.names D.goals) :
    ∀ c ∈ (D.translate v t).support, c ∈ D.cells := by
  induction t with
  | name x =>
    rw [translate]
    split
    · rename_i h
      intro c mem
      obtain rfl := List.mem_singleton.mp mem
      exact D.reachable ((D.mem_active _).mpr ⟨h,visible _ (.head _)⟩) m
    · intro c h; contradiction
  | meet l r ih jh | join l r ih jh =>
    rw [translate,Circuit.support,List.forall_mem_append]
    exact ⟨ih fun _ h => visible _ (List.mem_append_left _ h),
      jh fun _ h => visible _ (List.mem_append_right _ h)⟩
  | _ => intro c h; contradiction

def requirement (v : Point p) (e : Edge p) : Rule (Cell p) :=
  ⟨D.translate v e.left,D.translate v e.right⟩

def obligations := D.rows.flatMap fun v => D.goals.map (D.requirement v)

def system : System (Cell p) := ⟨links D.cells ++ D.obligations⟩

theorem links_iff (f : Table p) :
    (∀ r ∈ links D.cells, r.holds f) ↔ D.Coherent f := by
  constructor
  · intro ok a ma b mb le
    by_cases same : a = b
    · rw [same]; exact id
    · exact ok _ ((mem_links ..).mpr ⟨a,ma,b,mb,le,same,rfl⟩)
  · intro ok r mem
    obtain ⟨a,ma,b,mb,h,_,rfl⟩ := (mem_links ..).mp mem
    exact ok _ ma _ mb h

theorem obligations_iff (f : Table p) :
    (∀ r ∈ D.obligations, r.holds f) ↔ D.Gets f := by
  simp only [obligations,List.forall_mem_flatMap,List.forall_mem_map,requirement,
    Rule.holds,translation]
  exact Iff.rfl

theorem system_iff (f : Table p) : D.system.Models f ↔ D.Good f := by
  rw [System.Models,system,List.forall_mem_append,links_iff,obligations_iff]
  rfl

theorem covered (r : Rule (Cell p)) (mem : r ∈ D.system.rules) :
    (∀ c ∈ r.lhs.support, c ∈ D.cells) ∧ (∀ c ∈ r.rhs.support, c ∈ D.cells) := by
  rcases List.mem_append.mp mem with order | goal
  · obtain ⟨a,ma,b,mb,_,_,rfl⟩ := (mem_links ..).mp order
    simp only [link,Circuit.support,List.forall_mem_singleton]
    exact ⟨ma,mb⟩
  · obtain ⟨v,mv,goal⟩ := List.mem_flatMap.mp goal
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp goal
    exact ⟨D.support mv (fun _ h => List.mem_flatMap.mpr ⟨_,me,List.mem_append_left _ h⟩),
      D.support mv (fun _ h => List.mem_flatMap.mpr ⟨_,me,List.mem_append_right _ h⟩)⟩

theorem cover : D.system.Covered D.cells := fun _ m => (D.covered _ m).2

theorem dual_cover : D.system.dual.Covered D.cells := by
  intro r m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  rw [Rule.dual,Circuit.dual_support]
  exact (D.covered q mq).1

end Task
end InvarGenT.Lattice.Multi
