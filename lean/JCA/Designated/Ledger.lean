import JCA.Designated.Join

namespace JCA.Designated.Tracks
open Raw

variable {S B : Type} {rank : S → Nat}

structure Key (rank : S → Nat) (B : Type) where
  src : Shade
  dst : Shade
  stamp : Stamp rank B

def Enabled (R : Bool → Rules rank) (k : Key rank B) : Prop :=
  match k.stamp with
  | .shade | .endAt _ => k.src ≠ k.dst ∧ adj k.src k.dst
  | .change x y => step k.src k.dst ∧ R k.src.1 x y
  | .last _ => step k.src k.dst

abbrev Slot (R : Bool → Rules rank) (B : Type) := Subtype (Enabled (B := B) R) × Bool

def ends (goal : B → Shade → Raw rank B) (k : Key rank B) : Raw rank B × Raw rank B :=
  match k.stamp with
  | .shade => (ink k.src,ink k.dst)
  | .endAt b => (stop b k.src,stop b k.dst)
  | .change x y => (paint k.src x,paint k.dst y)
  | .last b => (finish goal b k.src,stop b k.dst)

variable {R : Bool → Rules rank} (goal : B → Shade → Raw rank B)

def left (s : Slot R B) : Raw rank B :=
  if s.2 then (ends goal s.1.val).1 else (ends goal s.1.val).2

def right (s : Slot R B) : Raw rank B :=
  mark s.1.val.src s.1.val.dst s.1.val.stamp

theorem edge (k : Subtype (Enabled (B := B) R)) :
    Edge R goal k.val.src k.val.dst k.val.stamp (ends goal k.val).1 (ends goal k.val).2 := by
  rcases k with ⟨⟨c,d,t⟩,h⟩
  cases t with
  | shade => exact .shade h.1 h.2
  | endAt => exact .endAt h.1 h.2
  | change => exact .change h.1 h.2
  | last => exact .last h

theorem probe (s : Slot R B) :
    Port R goal s.1.val.src s.1.val.dst s.1.val.stamp (left goal s) := by
  refine ⟨_,_,edge goal s.1,?_⟩
  unfold left
  split <;> simp

theorem ownership (s : Slot R B) :
    owner (left goal s) = some (if s.2 then s.1.val.src else s.1.val.dst) := by
  unfold left
  split
  · exact (edge goal s.1).info.2.2.1
  · exact (edge goal s.1).info.2.2.2

/-- No ordinary slot contains a marker as its root, irrespective of
    the data assigned at the test endpoints. -/
theorem separates (s : Slot R B) (c d k) : left goal s ≠ mark c d k := by
  intro eq
  have bad := ownership goal s
  rw [eq] at bad
  exact Option.noConfusion (show none = some _ from bad)

theorem distinct_probes (s t : Slot R B)
    (l : left goal s = left goal t) (r : right s = right t) : s = t := by
  obtain ⟨s,i⟩ := s
  obtain ⟨t,j⟩ := t
  have e : s = t := by
    apply Subtype.ext
    cases s with
    | mk x h =>
      cases t with
      | mk y g =>
        cases x; cases y
        cases r
        rfl
  subst t
  have own := (ownership goal (s,i)).symm.trans ((congrArg owner l).trans (ownership goal (s,j)))
  have neq := (edge goal s).info.1
  cases i <;> cases j <;> simp_all [Ne.symm neq]

variable {goal} {c d : Shade} {k : Stamp rank B} {x y : Raw rank B}

theorem enabled (e : Edge R goal c d k x y) : Enabled R (Key.mk c d k) := by
  cases e with
  | shade ne a | endAt ne a => exact ⟨ne,a⟩
  | change s h => exact ⟨s,h⟩
  | last s => exact s

theorem port_index (h : Port R goal c d k x) :
    ∃ s : Slot R B, left goal s = x ∧ right s = mark c d k := by
  obtain ⟨l,r,e,h⟩ := h
  let key : Subtype (Enabled (B := B) R) := ⟨⟨c,d,k⟩,enabled e⟩
  obtain ⟨a,b⟩ := (edge goal key).unique e
  rcases h with rfl|rfl
  · exact ⟨(key,true),a,rfl⟩
  · exact ⟨(key,false),b,rfl⟩

end JCA.Designated.Tracks
