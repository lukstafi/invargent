import InvarGenT.Multi.Budget
import InvarGenT.Multi.Prime

/- Add a fresh bit to the hidden tuple and a fresh public selector.
   Each comparison is required just when the two bits differ. -/
namespace InvarGenT.Lattice.Multi.Double
variable {p : Order}

def raise : Tree p → Tree p
  | .name x => .name (x+2)
  | .meet l r => .meet (raise l) (raise r)
  | .join l r => .join (raise l) (raise r)
  | t => t

def drop (v : Point p) : Point p := ⟨v.w, fun x => v.env (x+2)⟩

theorem raised (v : Point p) (t : Tree p) : v.val (raise t) = (drop v).val t := by
  induction t with
  | meet l r ih jh =>
    change (v.val (raise l) && v.val (raise r)) = _
    rw [ih,jh]
    rfl
  | join l r ih jh =>
    change (v.val (raise l) || v.val (raise r)) = _
    rw [ih,jh]
    rfl
  | _ => rfl

def guard (e : Edge p) : Edge p :=
  ⟨.meet (raise e.left) (.join (.name 0) (.name 1)),
    .join (raise e.right) (.meet (.name 0) (.name 1))⟩

theorem guard_iff (v : Point p) (e : Edge p) :
    (guard e).holds v.atBit v.env ↔
      (v.env 0 ≠ v.env 1 → e.holds (drop v).atBit (drop v).env) := by
  change ((v.val (raise e.left) && (v.env 0 || v.env 1)) = true →
      (v.val (raise e.right) || (v.env 0 && v.env 1)) = true) ↔
    (v.env 0 ≠ v.env 1 → (drop v).val e.left → (drop v).val e.right)
  rw [raised,raised]
  cases v.env 0 <;> cases v.env 1 <;> simp

def wrap (D : Task p) : Task p :=
  ⟨[],D.goals.map guard,0::D.hidden.map (·+2),fun _ => []⟩

theorem shifted (D : Task p) (x : Name) : x+2 ∈ (wrap D).hidden ↔ x ∈ D.hidden := by
  simp [wrap]

variable {D : Task p} {t : Terms p}

def tail (t : Terms p) : Terms p := fun x => t (x+2)

theorem closed (sc : (wrap D).Scoped t) (x : Name) (m : x ∈ (wrap D).hidden) :
    (t x).InScope [] := sc x m

theorem tail_scope (sc : (wrap D).Scoped t) : D.Scoped (tail t) := by
  intro x m y my
  exact (List.not_mem_nil (closed sc _ ((shifted ..).mpr m) y my)).elim

theorem drop_write (sc : (wrap D).Scoped t) (v : Point p) :
    drop ((wrap D).write v (fun x => v.val (t x))) =
    D.write (drop v) (fun x => (drop v).val (tail t x)) := by
  unfold drop Task.write
  congr 1
  funext x
  dsimp
  simp only [shifted]
  split
  · rename_i mx
    have eq : Point.Same [] v (drop v) := ⟨rfl,by simp⟩
    exact eq.agree _ (closed sc _ ((shifted ..).mpr mx))
  · rfl

theorem passes_iff (sc : (wrap D).Scoped t) (v : Point p) :
    (wrap D).passes t v ↔ (v.val (t 0) ≠ v.env 1 → D.passes (tail t) (drop v)) := by
  let w := (wrap D).write v (fun x => v.val (t x))
  have zero : w.env 0 = v.val (t 0) := rfl
  have one : w.env 1 = v.env 1 := by simp [w,Task.write,wrap]
  change (∀ e ∈ D.goals.map guard, e.holds w.atBit w.env) ↔ _
  rw [List.forall_mem_map]
  have eq : drop w = _ := drop_write sc v
  simp only [guard_iff,zero,one,eq]
  exact ⟨fun h ne e m => h _ m ne,fun h e m ne => h ne e m⟩

/-- No new witness can evade the original goals. Set the public bit
    opposite to the hidden bit and recover a witness for the tail. -/
theorem reflects {r : Reading} (yes : (wrap D).Solvable r) : D.Solvable r := by
  obtain ⟨t,sc,ok⟩ := yes
  refine ⟨tail t,tail_scope sc,?_⟩
  by_cases live : r.Live D.pre
  · apply (D.local_iff live _).mp
    intro u _
    let v : Point p := ⟨u.w,fun x => if x = 1 then !u.val (t 0) else u.env (x-2)⟩
    have force : v.val (t 0) ≠ v.env 1 := by
      have eq : Point.Same [] v u := ⟨rfl,by simp⟩
      rw [eq.agree _ (closed sc _ (.head _))]
      simp [v]
    have eq : drop v = u := by
      unfold drop v
      simp
    have good : (wrap D).passes t v := ((wrap D).local_iff r.live_nil _).mpr ok v
      (by simp [wrap,Point.satisfies,Satisfies])
    have got := (passes_iff sc v).mp good force
    rwa [eq] at got
  · exact D.vacuous live _

def Fits (D : Task p) (m : Nat) :=
  ∀ vs : List (Point p), vs.length < m → ∃ t, D.Scoped t ∧ ∀ v ∈ vs, D.passes t v

/-- The two classes of rows ask for disjoint hidden-bit assignments.
    Enable only the smaller class, then use the original construction. -/
theorem doubles {m : Nat} (empty : ∀ x, D.scope x = []) (fits : Fits D m) :
    Fits (wrap D) (2*m) := by
  intro vs few
  have side : ∃ b : Bool, (vs.filter fun v => v.env 1 != b).length < m := by
    have split : (vs.filter fun v => v.env 1 != false).length +
        (vs.filter fun v => v.env 1 != true).length = vs.length := by
      clear few
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        cases eq : v.env 1 <;> simp [eq] at * <;> omega
    by_cases h : (vs.filter fun v => v.env 1 != false).length < m
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,small⟩ := side
  let selected := vs.filter (fun v => v.env 1 != b)
  obtain ⟨u,scope,yes⟩ := fits (selected.map drop) (by rwa [List.length_map])
  let t : Terms p := fun x => if x = 0 then (if b then .top else .bot) else u (x-2)
  have sc : (wrap D).Scoped t := by
    intro x mx y my
    rcases List.mem_cons.mp mx with rfl | h
    · cases b <;> simp [t,Tree.reads] at my
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
      have eq : t (x+2) = u x := by simp [t]
      rw [eq] at my
      have nope := scope _ m y my
      simp [Task.available,empty] at nope
  refine ⟨t,sc,fun v mv => (passes_iff sc v).mpr fun ne => ?_⟩
  have bit : v.val (t 0) = b := by cases b <;> rfl
  have mem : v ∈ selected := List.mem_filter.mpr ⟨mv,bne_iff_ne.mpr (bit ▸ ne.symm)⟩
  have tail_eq : tail t = u := by funext x; simp [tail,t]
  rw [tail_eq]
  exact yes _ (List.mem_map.mpr ⟨_,mem,rfl⟩)

end InvarGenT.Lattice.Multi.Double
