import InvarGenT.Multi.Prime
import InvarGenT.Lattice.Capture

/- An arbitrary propositional CNF can be encoded using a single Boolean
   row, no generator, no premise and no visible input. -/
namespace InvarGenT.Lattice.Multi.SAT
open Search

abbrev plain := discrete 0

structure Clause where
  negative : List Name
  positive : List Name

def Clause.holds (c : Clause) (a : Bits Name) :=
  (∀ x ∈ c.negative, a x) → ∃ y ∈ c.positive, a y

def Sat (cs : List Clause) := ∃ a, ∀ c ∈ cs, c.holds a

def Clause.edge (c : Clause) : Edge plain :=
  ⟨meets (c.negative.map Tree.name),joins (c.positive.map Tree.name)⟩

def encode (cs : List Clause) : Task plain :=
  ⟨[],cs.map Clause.edge,cs.flatMap (fun c => c.negative ++ c.positive),fun _ => []⟩

theorem edge_iff (c : Clause) (v : Point plain) :
    c.edge.holds v.atBit v.env ↔ c.holds v.env := by
  change (v.val (meets _) → v.val (joins _)) ↔ _
  rw [meets_iff,joins_iff]
  constructor
  · intro h all
    obtain ⟨t,m,yes⟩ := h (List.forall_mem_map.mpr all)
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact ⟨_,mx,yes⟩
  · intro h all
    obtain ⟨x,mx,yes⟩ := h (List.forall_mem_map.mp all)
    exact ⟨_,List.mem_map.mpr ⟨x,mx,rfl⟩,yes⟩

theorem exact_encoding (cs : List Clause) (r : Reading) :
    (encode cs).Solvable r ↔ Sat cs := by
  constructor
  · rintro ⟨t,_,ok⟩
    let v : Point plain := ⟨plain.empty,fun _ => false⟩
    let w := (encode cs).write v (fun x => v.val (t x))
    have localOk := ((encode cs).local_iff r.live_nil _).mpr ok v
      (by simp [encode,Point.satisfies,Satisfies])
    exact ⟨w.env,fun c m => (edge_iff _ w).mp (localOk _ (List.mem_map.mpr ⟨c,m,rfl⟩))⟩
  · rintro ⟨a,model⟩
    let t : Terms plain := fun x => if a x then .top else .bot
    refine ⟨t,?_,((encode cs).local_iff r.live_nil _).mp ?_⟩
    · intro x _ y m
      by_cases h : a x <;> simp [t,h,Tree.reads] at m
    intro v _ e m
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
    let w := (encode cs).write v (fun x => v.val (t x))
    have read (x : Name) (mem : x ∈ c.negative ++ c.positive) : w.env x = a x := by
      have h : x ∈ (encode cs).hidden := List.mem_flatMap.mpr ⟨c,mc,mem⟩
      cases bit : a x <;> simp [w,Task.write,h,t,bit,Point.val,Tree.eval,Point.atBit,boolDL]
    apply (edge_iff _ w).mpr
    intro all
    obtain ⟨y,my,on⟩ := model _ mc fun x mx => by
      rw [← read x (List.mem_append_left _ mx)]
      exact all _ mx
    exact ⟨_,my,(read y (List.mem_append_right _ my)).trans on⟩

theorem no_inputs (cs : List Clause) : (encode cs).inputs = [] := by
  have support (xs : List Name) :
      (meets (p:=plain) (xs.map Tree.name)).reads = xs ∧
      (joins (p:=plain) (xs.map Tree.name)).reads = xs := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => simp [meets,joins,Tree.reads,ih]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hit
  simp [Task.inputs,encode,Point.names,List.mem_flatMap] at hit
  obtain ⟨⟨e,⟨c,m,rfl⟩,inClause⟩,no⟩ := hit
  simp only [Clause.edge,(support _).1,(support _).2] at inClause
  exact inClause.elim (no c m).1 (no c m).2

theorem one_row (cs : List Clause) : (encode cs).rows.length = 1 := by
  rw [Task.rows,no_inputs]
  rfl

end InvarGenT.Lattice.Multi.SAT
