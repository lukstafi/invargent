import JCA.Designated.Decode

namespace JCA.Designated.Tracks.Binary
open JCA.Binary (Cover)
open Forbidden Pattern
noncomputable section
open Classical

theorem size_f (x y : T) : (f x y).nodes = x.nodes + y.nodes + 1 := by
  change x.nodes + (y.nodes + 0) + 1 = _
  rfl

theorem size_tag (i) : (tag i).nodes = 2*i+3 := by
  have ha : a.nodes = 1 := rfl
  induction i with
  | zero => rfl
  | succ i ih => rw [tag,size_f,ih,ha]; omega

variable {S X : Type} {r : S → Nat} {R : Bool → Rules r}
    (C : Table R (Option X)) (m : Cover (Marker R (Option X))) (v : Cover X)
    (root : Tree r) (u t : Pattern r X) (x : Fin (dim v) → T)

def lhs := atRow (translate (questions m v root u t) (frame C)).L x
def rhs (i : Fin (width m)) := mark C (slot m i).1

theorem columns : Columns (lhs C m v root u t x) (rhs C m) := by
  constructor
  · intro i j
    obtain ⟨g,args,h⟩ := left_root m v root u t j
    unfold lhs atRow rhs mark
    simp only [translate,h,eval_node,size_f,size_tag,index,Table.offset]
    have := C.marks.number_lt (slot m i).1
    omega
  · intro i
    obtain ⟨g,args,h⟩ := left_root m v root u t i
    unfold lhs atRow
    simp only [translate,h,eval_node]
    exact ⟨_,rfl⟩
  · intro i
    unfold rhs mark
    cases C.marks.number (slot m i).1 <;> exact ⟨_,_,_,rfl⟩

theorem left_obj (i) :
    run C (lhs C m v root u t x i) =
      .obj (atRow (questions m v root u t).L (fun j => decode C (x j)) i) := by
  obtain ⟨g,args,h⟩ := left_root m v root u t i
  simp only [lhs,atRow,translate,h,object]

theorem paired (i j)
    (l : lhs C m v root u t x i = lhs C m v root u t x j)
    (h : rhs C m i = rhs C m j) : i = j := by
  have a := congrArg (run C) l
  rw [left_obj,left_obj] at a
  have b := congrArg (run C) h
  unfold rhs at b
  rw [run_mark,run_mark] at b
  exact unique_pair m v root u t _ i j (State.obj.inj a)
    (Sum.inl.inj (Tree.node.inj (State.obj.inj b)).1)

/-- Distinct pairs exhaust the slots. Equal markers alone need not
    select equal slots, and neither do equal ordinary values. -/
theorem forces (w : Fin (width m) → T)
    (probes : ∀ i, ∃ b q : Pattern rank (Fin (width m)),
      b.eval (lhs C m v root u t x) = lhs C m v root u t x i ∧
      q.eval (lhs C m v root u t x) = rhs C m i ∧ b.eval w = q.eval w) :
    ∀ j, ∃ i, lhs C m v root u t x j = lhs C m v root u t x i ∧ w j = rhs C m i := by
  have hit (i) : ∃ j, lhs C m v root u t x j = lhs C m v root u t x i ∧ w j = rhs C m i := by
    obtain ⟨b,q,l,h,e⟩ := probes i
    exact probe (columns C m v root u t x) l h e
  let pick := fun i => (hit i).choose
  have inj (i j) (same : pick i = pick j) : i = j := by
    obtain ⟨li,ri⟩ := (hit i).choose_spec
    obtain ⟨lj,rj⟩ := (hit j).choose_spec
    exact paired C m v root u t x i j
      (li.symm.trans ((congrArg _ same).trans lj)) (ri.symm.trans ((congrArg w same).trans rj))
  intro j
  obtain ⟨i,rfl⟩ := onto inj id (Certificate.names _) (Certificate.mem_names) (fun _ _ e => e) j
  exact ⟨i,(hit i).choose_spec⟩

theorem binary_iff :
    Observed (translate (questions m v root u t) (frame C)) ↔
    Observed (questions m v root u t) := by
  refine ⟨?_,mapped _ _⟩
  rintro ⟨x,w,h⟩
  have perm := forces C m v root u t x w (by
    intro i
    obtain ⟨b,q,l,z,e⟩ := h (.probe (slot m i))
    obtain ⟨left,right⟩ := probe_pair m v root u t i
    simp only [translate,left,right,markerTerm,eval_mark] at l z
    exact ⟨b,q,l,z,e⟩)
  have objects (i) : run C (w i) = .obj (decode C (w i)) := by
    obtain ⟨j,_,eq⟩ := perm i
    rw [eq,decode,rhs,run_mark]; rfl
  refine ⟨fun i => decode C (x i),fun i => decode C (w i),?_⟩
  intro j
  obtain ⟨b,q,l,z,e⟩ := h j
  refine ⟨body C b,body C q,?_,?_,?_⟩
  · rw [← substitute C (left_obj C m v root u t x),lhs,l]
    exact decode_term _ _ _
  · rw [← substitute C (left_obj C m v root u t x),lhs,z]
    exact decode_term _ _ _
  · rw [← substitute C objects,← substitute C objects,e]

end
end JCA.Designated.Tracks.Binary
