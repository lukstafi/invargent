import InvarGenT.Multi.Size
import InvarGenT.Lattice.Capture
import InvarGenT.Multi.Prime

/- For n simultaneous outputs, a path of n+1 implications can require
   n+1 different Boolean rows. Even both Horn tests pass. -/
namespace InvarGenT.Lattice.Multi.Chain
open Search

abbrev plain := discrete 0
def key (i : Nat) := 2*i + 1
def out (i : Nat) := 2*i

def earlier (i : Nat) : Tree plain := joins ((List.range i).map (fun j => .name (key j)))

def step (n i : Nat) : Edge plain :=
  let prev := if i = 0 then Tree.top else Tree.name (out (i-1))
  let next := if i = n then Tree.bot else Tree.name (out i)
  ⟨.meet (.name (key i)) prev, .join next (earlier i)⟩

def path (n : Nat) : Task plain :=
  ⟨[],(List.range (n+1)).map (step n),(List.range n).map out,fun _ => []⟩

theorem output (n i : Nat) : out i ∈ (path n).hidden ↔ i < n := by
  simp [path,out]
  exact ⟨fun ⟨_,_,_⟩ => by omega, fun h => ⟨i,h,rfl⟩⟩

theorem input (n i : Nat) : key i ∉ (path n).hidden := by
  simp [path,out,key]
  omega

private theorem width (n : Nat) (xs : List Nat) :
    (path n).width .low (joins (xs.map (fun j => Tree.name (key j)))) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [joins,Task.width,input,ih]

theorem horn (n : Nat) : (path n).horn .low ∧ (path n).horn .high := by
  constructor
  · rw [Task.horn,List.all_eq_true]
    intro e m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    by_cases h : i = n <;> simp [step,Task.width,earlier,width,h]
    split <;> decide
  · rw [Task.horn,List.all_eq_true]
    intro e m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    by_cases h : i = 0 <;> simp [step,Task.width,input,h]
    split <;> decide

def Trigger (v : Point plain) (i : Nat) :=
  v.env (key i) ∧ ∀ j < i, ¬v.env (key j)

def Pass (n i : Nat) (f : Name → Bool) :=
  (i = 0 ∨ f (out (i-1))) → i < n ∧ f (out i)

theorem earlier_iff (n i : Nat) (v : Point plain) (f : Name → Bool) :
    ((path n).write v f).val (earlier i) ↔ ∃ j < i, v.env (key j) := by
  rw [earlier,joins_iff]
  constructor
  · rintro ⟨t,m,yes⟩
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    exact ⟨j,List.mem_range.mp mj,by simpa [Point.val,Tree.eval,Task.write,input] using yes⟩
  · rintro ⟨j,h,yes⟩
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩,
      by simpa [Point.val,Tree.eval,Task.write,input] using yes⟩

theorem step_iff (v : Point plain) {n i : Nat} (le : i ≤ n) (f : Name → Bool) :
    (step n i).holds ((path n).write v f).atBit ((path n).write v f).env ↔
      (Trigger v i → Pass n i f) := by
  let w := (path n).write v f
  let prev : Tree plain := if i = 0 then .top else .name (out (i-1))
  let next : Tree plain := if i = n then .bot else .name (out i)
  have a : w.env (key i) = v.env (key i) := if_neg (input _ _)
  have b : w.val prev ↔ i = 0 ∨ f (out (i-1)) := by
    by_cases h : i = 0
    · simp [prev,h,Point.val,Tree.eval,Point.atBit,boolDL]
    · have lt : i-1 < n := by omega
      simp [prev,h,w,Point.val,Tree.eval,Task.write,output,lt]
  have c : w.val next ↔ i < n ∧ f (out i) := by
    by_cases h : i = n
    · simp [next,h,Point.val,Tree.eval,Point.atBit,boolDL]
    · have lt : i < n := by omega
      simp [next,h,w,Point.val,Tree.eval,Task.write,output,lt]
  change ((w.env (key i) && w.val prev) = true →
      (w.val next || w.val (earlier i)) = true) ↔ _
  rw [Bool.and_eq_true,Bool.or_eq_true,a,b,c,earlier_iff]
  constructor
  · intro h trg prior
    exact (h ⟨trg.1,prior⟩).resolve_right fun ⟨j,lt,m⟩ => trg.2 _ lt m
  · rintro h ⟨on,prior⟩
    by_cases someKey : ∃ j < i, v.env (key j)
    · exact .inr someKey
    · exact .inl (h ⟨on,fun j lt m => someKey ⟨j,lt,m⟩⟩ prior)

def row (i : Nat) : Point plain := ⟨plain.empty,fun x => decide (x = key i)⟩

theorem selected (i : Nat) : Trigger (row i) i := by
  simp [Trigger,row,key]
  omega

/-- Each step gets its own row. Empty scopes force each term to be
    constant across these rows. -/
theorem impossible (n : Nat) (r : Reading) : ¬ (path n).Solvable r := by
  rintro ⟨t,sc,ok⟩
  let f := fun x => (row 0).val (t x)
  have all (i : Nat) (le : i ≤ n) : Pass n i f := by
    have good := ((path n).local_iff r.live_nil _).mpr ok (row i)
      (by simp [path,Point.satisfies,Satisfies])
    have same : (path n).write (row i) (fun x => (row i).val (t x)) =
        (path n).write (row i) f := by
      unfold Task.write
      congr 1
      funext x
      split
      · rename_i mem
        have eq : Point.Same ((path n).available x) (row i) (row 0) :=
          ⟨rfl,by simp [path,Task.available]⟩
        exact eq.agree _ (sc _ mem)
      · rfl
    rw [same] at good
    exact (step_iff _ le f).mp
      (good _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)) (selected i)
  have reached (i : Nat) (le : i ≤ n) : i < n ∧ f (out i) := by
    induction i with
    | zero => exact all 0 le (.inl rfl)
    | succ i ih => exact all _ le (.inr (ih (by omega)).2)
  exact Nat.lt_irrefl n (reached n (Nat.le_refl n)).1

end InvarGenT.Lattice.Multi.Chain
