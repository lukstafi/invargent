import InvarGenT.Multi.Literal

namespace InvarGenT.Lattice.Multi.Normal
variable {p : Order}

/-- Omit the unit leaf when the list is nonempty. -/
def chain (b : Bool) : List (Tree p) → Tree p
  | [] => if b then .top else .bot
  | [x] => x
  | x::y::ys =>
    let tail := chain b (y::ys)
    if b then .meet x tail else .join x tail

theorem chain_scope (s : List Name) (b : Bool) (ts : List (Tree p)) :
    (chain b ts).InScope s ↔ ∀ t ∈ ts, t.InScope s := by
  induction ts with
  | nil => cases b <;> simp [chain,Tree.InScope,Tree.reads]
  | cons x xs ih =>
    cases xs with
    | nil => simp [chain]
    | cons y ys =>
      rw [List.forall_mem_cons,← ih,chain]
      cases b <;> simp [Tree.InScope,Tree.reads,or_imp,forall_and]

theorem chain_iff (v : Point p) (b : Bool) (ts : List (Tree p)) :
    v.val (chain b ts) = b ↔ ∀ t ∈ ts, v.val t = b := by
  induction ts with
  | nil => cases b <;> exact iff_of_true rfl (by simp)
  | cons x xs ih =>
    cases xs with
    | nil => simp [chain]
    | cons y ys =>
      rw [List.forall_mem_cons,← ih,chain]
      cases b with
      | true => exact iff_of_eq (Bool.and_eq_true (v.val x) (v.val (chain true (y::ys))))
      | false =>
        change (v.val x || v.val (chain false (y::ys))) = false ↔ _
        simp

abbrev Form (p : Order) := List (List (Literal p))

def Uses (s : List Name) (ys : Form p) :=
  ∀ xs ∈ ys, ∀ x ∈ xs, x ∈ Literal.language p s

/-- A DNF when b is true, a CNF when b is false. -/
def term (b : Bool) (ys : Form p) :=
  chain (!b) (ys.map fun xs => chain b (xs.map Literal.term))

theorem in_scope {s : List Name} {ys : Form p} (ok : Uses s ys) (b : Bool) :
    (term b ys).InScope s := by
  simp only [term,chain_scope,List.forall_mem_map]
  exact fun xs m x mx => Literal.in_scope (ok xs m x mx)

theorem term_iff (v : Point p) (b : Bool) (ys : Form p) :
    v.val (term b ys) = b ↔ ∃ xs ∈ ys, ∀ x ∈ xs, x.read v = b := by
  have diff (z : Bool) : z = b ↔ ¬ z = !b := by cases b <;> cases z <;> decide
  rw [diff,term,chain_iff,List.forall_mem_map]
  rw [Classical.not_forall]
  simp only [Classical.not_imp]
  simp only [← diff,chain_iff,List.forall_mem_map,Literal.read]

def order (b : Bool) (s : List Name) : Relation (Point p) where
  le u v := (Literal.language p s).all fun x => decide (x.read u = b → x.read v = b)
  refl _ := List.all_eq_true.mpr fun _ _ => decide_eq_true id
  trans h g := List.all_eq_true.mpr fun x m => decide_eq_true fun yes =>
    of_decide_eq_true (List.all_eq_true.mp g x m)
      (of_decide_eq_true (List.all_eq_true.mp h x m) yes)

theorem order_iff (b : Bool) (s : List Name) (u v : Point p) :
    (order b s).le u v ↔ ∀ x ∈ Literal.language p s, x.read u = b → x.read v = b := by
  simp only [order,List.all_eq_true,decide_eq_true_eq]

theorem positive (s : List Name) (u v : Point p) :
    (order true s).le u v ↔ Point.Above s u v := by
  rw [order_iff]
  exact ⟨fun h => ⟨fun i => h _ (Literal.gen_mem s i),
    fun x m => h _ (Literal.name_mem s x m)⟩,
    fun h _ m => Point.up h (Literal.in_scope m)⟩

theorem negative (s : List Name) (u v : Point p) :
    (order false s).le u v ↔ Point.Above s v u := by
  rw [← positive,order_iff,order_iff]
  have swap (a b : Bool) : (a = false → b = false) ↔ (b = true → a = true) := by
    cases a <;> cases b <;> decide
  simp only [swap]

def factors (b : Bool) (s : List Name) (v : Point p) :=
  (Literal.language p s).filter (fun x => x.read v == b)

def core (b : Bool) (s : List Name) (v : Point p) :=
  (Literal.order p b).minimal (factors b s v)

theorem core_iff (b : Bool) (s : List Name) (u v : Point p) :
    (∀ x ∈ core b s u, x.read v = b) ↔ (order b s).le u v := by
  rw [order_iff]
  constructor
  · intro h x m bit
    have present : x ∈ factors b s u := List.mem_filter.mpr ⟨m,beq_iff_eq.mpr bit⟩
    obtain ⟨y,my,le⟩ := (Literal.order p b).generates _ _ present
    exact Literal.move le v (h _ my)
  · intro h x m
    have found : x ∈ factors b s u := (Literal.order p b).subset m
    obtain ⟨mem,bit⟩ := List.mem_filter.mp found
    exact h x mem (beq_iff_eq.mp bit)

def compress (b : Bool) (s : List Name) (rows : List (Point p)) : Form p :=
  ((order b s).minimal rows).map (core b s)

theorem uses (b : Bool) (s : List Name) (rows : List (Point p)) :
    Uses s (compress b s rows) := by
  intro xs m x mx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
  exact (List.mem_filter.mp ((Literal.order p b).subset mx)).1

theorem compress_iff (v : Point p) (b : Bool) (s : List Name) (rows : List (Point p)) :
    v.val (term b (compress b s rows)) = b ↔ ∃ u ∈ rows, (order b s).le u v := by
  rw [term_iff]
  constructor
  · rintro ⟨xs,m,yes⟩
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
    exact ⟨u,(order b s).subset mem,(core_iff ..).mp yes⟩
  · rintro ⟨u,m,le⟩
    obtain ⟨w,mw,small⟩ := (order b s).generates rows _ m
    exact ⟨_,List.mem_map.mpr ⟨w,mw,rfl⟩,(core_iff ..).mpr ((order b s).trans small le)⟩

end InvarGenT.Lattice.Multi.Normal
