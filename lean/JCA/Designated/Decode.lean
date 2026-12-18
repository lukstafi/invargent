import JCA.Designated.DecoderState

namespace JCA.Designated.Tracks.Binary
open Pattern Branching

variable {S B X : Type} {r : S → Nat} {R : Bool → Rules r} (C : Table R B)

def run : T → State (Tree (native R B))
  | .node false _ => .atom
  | .node true xs => step C Tree.node (run (xs ⟨0,by decide⟩)) (run (xs ⟨1,by decide⟩))

def abstract : Pattern rank X → State (Pattern (native R B) X)
  | .hole x => .obj (.hole x)
  | .node false _ => .atom
  | .node true xs => step C node (abstract (xs ⟨0,by decide⟩)) (abstract (xs ⟨1,by decide⟩))

def decode (x : T) := read Tree.node (run C x)
def body (b : Pattern rank X) := read node (abstract C b)

theorem substitute {v : X → T} {w : X → Tree (native R B)} (objs : ∀ i, run C (v i) = .obj (w i))
    (b : Pattern rank X) : decode C (b.eval v) = (body C b).eval w := by
  have law : Hom (R := R) (B := B) node Tree.node (eval w) := fun _ _ => rfl
  have commutes (q : Pattern rank X) : run C (q.eval v) = (abstract C q).map (eval w) := by
    induction q with
    | hole i => exact objs i
    | node g args ih =>
      cases g
      · rfl
      · rw [eval,run,abstract,map_step C law,ih,ih]
  rw [decode,commutes,map_read law]; rfl

def tag : Nat → T
  | 0 => f a a
  | n+1 => f (tag n) a

def flag := f (tag 0) (tag 2)
def boxes : List T → T
  | [] => tag 1
  | t :: ts => f (f flag t) (boxes ts)

def encList : List (Pattern rank X) → Pattern rank X
  | [] => lift (tag 1)
  | t :: ts => fork (fork (lift flag) t) (encList ts)

@[simp] theorem eval_fork (x y : Pattern rank X) (v : X → T) :
    (fork x y).eval v = f (x.eval v) (y.eval v) := by
  rw [fork,eval,f]
  congr 1; funext i; split <;> rfl

theorem eval_list (v : X → T) (xs) : (encList xs).eval v = boxes (xs.map (eval v)) := by
  induction xs <;> simp_all [encList,boxes]

@[simp] theorem run_f (x y) : run C (f x y) = step C Tree.node (run C x) (run C y) := rfl
@[simp] theorem run_a : run C a = .atom := rfl

theorem run_tag (i : Nat) (hi : i ≤ C.last) : run C (tag i) = .tag i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tag,run_f,ih (by omega),run_a,step,if_pos (show i < C.last from hi)]

theorem run_flag : run C flag = .flag := by
  have room : 2 ≤ C.last := by unfold Table.last Table.offset; omega
  rw [flag,run_f,run_tag C 0 (by omega),run_tag C 2 room]; rfl

theorem run_boxes (xs : List T) (small : xs.length ≤ C.limit) :
    run C (boxes xs) = if xs.length = 0 then .tag 1 else .seq (xs.map (decode C)) := by
  induction xs with
  | nil =>
    exact run_tag C 1 (by unfold Table.last Table.offset; omega)
  | cons x xs ih =>
    rw [List.length_cons] at small
    rw [boxes,run_f,run_f,run_flag,ih (by omega)]
    cases xs with
    | nil =>
      change prepend C (decode C x) [] = _
      rw [prepend,if_pos (show ([] : List (Tree (native R B))).length < C.limit from small)]; rfl
    | cons y ys =>
      change prepend C (decode C x) ((y :: ys).map (decode C)) = _
      rw [prepend,if_pos (by rw [List.length_map]; exact small)]; rfl

noncomputable section
open Classical

def index (g : Ordinary S B) := C.offset + C.symbols.number g

def mark (k : Marker R B) := f (tag (C.marks.number k)) (tag 0)

def frame : Frames (native R B) rank where
  frame
    | .inl k => lift (mark C k)
    | .inr g => fork (lift a) (fork (lift (tag (index C g))) (encList (List.ofFn hole)))

theorem eval_mark (k : Marker R B) (xs) (v : X → T) :
    ((frame C).term (node (.inl k) xs)).eval v = mark C k := by
  rw [Frames.term,eval_sub]; exact eval_lift _ _

theorem eval_node (g : Ordinary S B) (xs) (v : X → T) :
    ((frame C).term (node (.inr g) xs)).eval v =
      f a (f (tag (index C g)) (boxes (List.ofFn fun i => ((frame C).term (xs i)).eval v))) := by
  rw [Frames.term,eval_sub]
  simp only [frame,eval_fork,eval_lift,eval_list,JCA.Binary.map_ofFn,eval]

theorem run_mark (k : Marker R B) :
    run C (mark C k) = .obj (.node (.inl k) Fin.elim0) := by
  have h := C.marks.number_lt k
  rw [mark,run_f,run_tag C _ (by unfold Table.last Table.offset; omega),
    run_tag C 0 (by omega)]
  change marker C Tree.node (C.marks.number k) = _
  rw [marker,dif_pos h]
  have e : C.marks.items.get ⟨C.marks.number k,h⟩ = k := C.marks.get_position k
  rw [e]

theorem apply_index (g : Ordinary S B) (ys : Fin (arity r g) → Tree (native R B)) :
    applyTag C Tree.node (index C g) (List.ofFn ys) = .pending (.node (.inr g) ys) := by
  have h : C.offset ≤ index C g ∧ index C g-C.offset < C.symbols.items.length := by
    have := C.symbols.number_lt g; unfold index; omega
  rw [applyTag,dif_pos h]
  have e : C.symbols.items.get ⟨index C g-C.offset,h.2⟩ = g := by
    refine (congrArg C.symbols.items.get ?_).trans (C.symbols.get_position g)
    apply Fin.ext; simp only [index,JCA.Binary.Cover.position]; omega
  rw [e]
  simp only [assemble,List.length_ofFn, dif_pos True.intro, List.get_eq_getElem, List.getElem_ofFn]
  rfl

theorem run_node (g : Ordinary S B) (ys : Fin (arity r g) → T) :
    run C (f a (f (tag (index C g)) (boxes (List.ofFn ys)))) =
      .obj (.node (.inr g) fun i => decode C (ys i)) := by
  have small : index C g ≤ C.last := by
    have := C.symbols.number_lt g
    unfold index Table.last; omega
  rw [run_f,run_a,run_f,run_tag C _ small,run_boxes C _ (by rw [List.length_ofFn]; exact C.room g)]
  have pending :
      step C Tree.node (.tag (index C g))
        (if (List.ofFn ys).length = 0 then .tag 1 else .seq ((List.ofFn ys).map (decode C))) =
      .pending (.node (.inr g) fun i => decode C (ys i)) := by
    have e := apply_index C g (fun i => decode C (ys i))
    rw [← JCA.Binary.map_ofFn] at e
    split
    · rename_i zero
      rw [List.length_eq_zero_iff.mp zero] at e
      exact e
    · exact e
  rw [pending]; rfl

theorem object (g : Letter R B) (xs) (v : X → T) :
    run C (((frame C).term (node g xs)).eval v) =
      .obj ((node g xs).eval (fun i => decode C (v i))) := by
  induction h : node g xs generalizing g xs with
  | hole => cases h
  | node s args ih =>
    cases h
    cases s with
    | inl k =>
      rw [eval_mark,run_mark,eval]
      congr 2; funext i; exact Fin.elim0 i
    | inr g =>
      rw [eval_node,run_node,eval]
      congr 2; funext i
      cases a : args i with
      | hole => rfl
      | node g ys =>
        rw [← a,decode,ih i g ys a.symm]; rfl

theorem decode_term (b : Pattern (native R B) X) (v : X → T) :
    decode C (((frame C).term b).eval v) = b.eval (fun i => decode C (v i)) := by
  cases b with
  | hole => rfl
  | node g xs => rw [decode,object]; rfl

end
end JCA.Designated.Tracks.Binary
