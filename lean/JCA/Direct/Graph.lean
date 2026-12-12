import JCA.Direct.Choices
import JCA.Direct.Witness

namespace JCA.Direct
open Words Monadic
variable {C I : Type} {n : Nat} (ts : List (Tip C n))

abbrev Arcs (C : Type) (n : Nat) := List (Vertex C n × Vertex C n)

def vertices := ts.map Sum.inl ++ ((names n).map Sum.inr : List (Vertex C n))

def insert (d : Arcs C n) : List (Edge (Wire C I n) (Vertex C n)) :=
  d.map (fun p => (.always,p)) ++ (names n).flatMap fun x =>
    ts.map fun t => (.tip x t,.inr x,.inl t)

def compatible [DecidableEq C] (f : Vertex C n → Vertex C n → Wire C I n)
    (a b : Tip C n) : CNF (Wire C I n) :=
  match a,b with
  | .inl i,.inl j => if i = j then [] else force (f (.inl a) (.inl b)) false
  | _,_ => []

def topology [DecidableEq C] (i : I) (d c : Arcs C n) :=
  let es := insert (I := I) ts d
  let R := Wire.path i
  let f := R es.length
  table (vertices ts) R es ++
    (ts.flatMap fun a => ts.flatMap (compatible f a)) ++
    c.flatMap fun p => force (f p.1 p.2) true

variable (all : ∀ t, t ∈ ts)
include all

theorem every (u : Vertex C n) : u ∈ vertices ts := by
  cases u with
  | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,all _,rfl⟩)
  | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,named _,rfl⟩)

variable {ts} {v : Wire C I n → Bool} {tips : Fin n → Tip C n}
    (sel : Selects v tips)
include sel

theorem insert_ok (d : Arcs C n) :
    Augments tips d (active v (insert ts d)) := by
  intro p
  simp only [active,insert,List.mem_map,List.mem_filter,List.mem_append,List.mem_flatMap]
  constructor
  · rintro ⟨e,⟨h,on⟩,rfl⟩
    rcases h with ⟨e,m,rfl⟩|⟨x,_,t,_,rfl⟩
    · exact .inl m
    · exact .inr ⟨x,by rw [attach,(sel.2 x t).mp on]⟩
  · rintro (m|⟨x,rfl⟩)
    · exact ⟨(.always,p),⟨.inl ⟨p,m,rfl⟩,sel.1⟩,rfl⟩
    · exact ⟨(.tip x (tips x),attach tips x),
        ⟨.inr ⟨x,named _,_,all _,rfl⟩,(sel.2 ..).mpr rfl⟩,rfl⟩

variable [DecidableEq C]

def GraphOK (tips : Fin n → Tip C n) (d c : Arcs C n) :=
  let r := classes (projected tips d)
  (∀ z w : C, r (.inl z) = r (.inl w) → z = w) ∧
  ConstantOn (projected tips c) r

def Accurate (v : Wire C I n → Bool) (ts : List (Tip C n)) (i : I) (d : Arcs C n) :=
  let es := insert (I := I) ts d
  ∀ k, k ≤ es.length → ∀ x y, v (.path i k x y) = book v es k x y

theorem topology_iff (i : I) (d c : Arcs C n) :
    Allowed v (topology ts i d c) ↔
    Allowed v (table (vertices ts) (Wire.path i) (insert ts d)) ∧ GraphOK tips d c := by
  let es := insert (I := I) ts d
  have spec (h : Allowed v (table (vertices ts) (Wire.path i) es)) (a b) :
      v (.path i es.length a b) ↔
      classes (projected tips d) (projectsTo tips a) =
        classes (projected tips d) (projectsTo tips b) :=
    (table_read _ _ (every _ all) v h _ _).trans (augmented (insert_ok all sel d) _ _)
  simp only [topology,allows_both,allows_each,allows_force,all,forall_const,
    GraphOK,ConstantOn,projected,List.forall_mem_map]
  constructor
  · rintro ⟨⟨h,sep⟩,link⟩
    refine ⟨h,fun z w eq => ?_,fun p m => (spec h _ _).mp (link p m)⟩
    by_cases e : z = w
    · exact e
    have bad := sep (.inl z) (.inl w)
    have on := (spec h (.inl (.inl z)) (.inl (.inl w))).mpr eq
    simp only [compatible,e,if_false,allows_force] at bad
    exact absurd (on.symm.trans bad) (by decide)
  · rintro ⟨h,sep,link⟩
    refine ⟨⟨h,?_⟩,fun p m => (spec h _ _).mpr (link p m)⟩
    rintro (z|a) (w|b) <;> simp only [compatible,allows_empty]
    split
    · exact allows_empty _
    · rename_i ne
      rw [allows_force]
      exact Bool.eq_false_iff.mpr fun on => ne (sep _ _ ((spec h _ _).mp on))

end JCA.Direct

namespace JCA.Direct
open Words Monadic

variable {C I : Type} {n : Nat} [DecidableEq C] (ts : List (Tip C n))
    (tips : Fin n → Tip C n) (D : I → Arcs C n)

def setup : Wire C I n → Bool
  | .always => true
  | .tip x t => decide (tips x = t)
  | .path _ _ _ _ => false

def valuation : Wire C I n → Bool
  | .path i k x y => book (setup (I := I) tips) (insert ts (D i)) k x y
  | w => setup tips w

theorem valuation_selects : Selects (valuation ts tips D) tips :=
  ⟨rfl,fun _ _ => decide_eq_true_iff⟩

theorem valuation_accurate (i) : Accurate (valuation ts tips D) ts i (D i) := by
  intro k _ x y
  rw [valuation]
  have eq : ∀ e ∈ insert (I := I) ts (D i), setup tips e.1 = valuation ts tips D e.1 := by
    intro e m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      rfl
    · obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      rfl
  have same (es : List (Edge (Wire C I n) (Vertex C n))) (sub : es ⊆ insert ts (D i)) :
      active (setup tips) es = active (valuation ts tips D) es := by
    unfold active
    congr 1
    exact List.filter_congr fun e m => eq e (sub m)
  simp only [book,same _ (List.drop_subset ..)]

end JCA.Direct
