import JCA.Designated.FiniteTracks
import JCA.Designated.Guarded
import JCA.Instance.Enumeration

namespace JCA.Designated.Tracks
open JCA.Binary (Cover)
open Forbidden

variable {S B X Y : Type} {r : S → Nat}

noncomputable section
open Classical

def uniqueCover (c : Cover X) : Cover X :=
  ⟨Decision.distinct c.items,fun x => (Decision.mem_distinct ..).mpr (c.complete x)⟩

theorem unique_nd (c : Cover X) : (uniqueCover c).items.Nodup := Decision.distinct_nodup _

theorem position_get [DecidableEq X] (c : Cover X) (i : Fin (uniqueCover c).items.length) :
    (uniqueCover c).position ((uniqueCover c).items.get i) = i := by
  have ne := List.pairwise_iff_getElem.mp (unique_nd c)
  let j := (uniqueCover c).position ((uniqueCover c).items.get i)
  have e : (uniqueCover c).items.get j = (uniqueCover c).items.get i := (uniqueCover c).get_position _
  rcases Nat.lt_trichotomy j.val i.val with l|h|l
  · exact (ne _ _ j.isLt i.isLt l e).elim
  · exact Fin.ext h
  · exact (ne _ _ i.isLt j.isLt l e.symm).elim

def product (s : Cover X) (t : Cover Y) : Cover (X × Y) where
  items := s.items.flatMap fun x => t.items.map fun y => (x,y)
  complete xy := List.mem_flatMap.mpr ⟨xy.1,s.complete _,List.mem_map.mpr ⟨xy.2,t.complete _,rfl⟩⟩

def labels (v : Cover X) : Cover (Option X) where
  items := none :: v.items.map some
  complete
    | none => .head _
    | some x => .tail _ (List.mem_map.mpr ⟨x,v.complete _,rfl⟩)

def finCover (n : Nat) : Cover (Fin n) := ⟨Certificate.names n,Certificate.mem_names⟩

abbrev DVar (X : Type) := (X × Shade) ⊕ (Option X × Index)

def dataCover (v : Cover X) := uniqueCover
  ((product v (⟨shades,all_shades⟩ : Cover Shade)).sum (product (labels v) (finCover 17)))

abbrev Marker (R : Bool → Rules r) (B : Type) := Subtype (Enabled (B := B) R)

variable (root : Tree r) (rules : List (Tree r × Tree r)) (s : Cover S) (v : Cover X)

/-- Filter before numbering. An unused port would give a body an extra
    argument at its second evaluation. -/
def markers : Cover (Marker (table root (system rules)) (Option X)) where
  items := (keys root rules s.items (labels v).items).filterMap fun k =>
    if h : Enabled (table root (system rules)) k then some ⟨k,h⟩ else none
  complete k := List.mem_filterMap.mpr ⟨k.val,
    bounded root rules _ _ s.complete (labels v).complete k.val k.property,dif_pos k.property⟩

end

variable {R : Bool → Rules r}

theorem shared (goal : B → Shade → Raw r B) (k : Marker R B) :
    right (k,true) = right (k,false) ∧ left goal (k,true) ≠ left goal (k,false) :=
  ⟨rfl,fun e => Bool.noConfusion (Prod.mk.inj (distinct_probes goal (k,true) (k,false) e rfl)).2⟩

abbrev Expr (r : S → Nat) (X : Type) := Body r (Option X) (DVar X)

def showAt (c : Shade) : Pattern r X → Expr r X
  | .hole x => .port (.inl (x,c))
  | .node g xs => .ctor g (.quote (.ink c)) fun i => showAt c (xs i)

def datum (x : DVar X → Value r X) : Data r X := fun i c => x (.inl (i,c))
def lists (x : DVar X → Value r X) (b : Option X) : Row r (Option X) := fun i => x (.inr (b,i))

theorem show_eval (x : DVar X → Value r X) (c : Shade) (t : Pattern r X) :
    readAt x (showAt c t) = display (datum x) c t := by
  induction t with
  | hole => rfl
  | node g args ih =>
    rw [showAt,readAt,display]
    exact congrArg _ (funext ih)

def endpointB (t : Pattern r X) (b : Option X) (c : Shade) : Expr r X :=
  match b with
  | none => showAt c t
  | some i => .port (.inl (i,c))

def column (t : Pattern r X) (i : Slot R (Option X)) : Expr r X :=
  let k := i.1.val
  match k.stamp with
  | .last b =>
    if i.2 then .cell b (.quote (.ink k.src)) (endpointB t b k.src) (.quote (.stop b k.src))
    else .quote (.stop b k.dst)
  | .shade => .quote (.ink (if i.2 then k.src else k.dst))
  | .endAt b => .quote (.stop b (if i.2 then k.src else k.dst))
  | .change x y => .quote (if i.2 then paint k.src x else paint k.dst y)

theorem col_eval (x : DVar X → Value r X) (t : Pattern r X) (i : Slot R (Option X)) :
    readAt x (column t i) = left (endpoint (datum x) t) i := by
  rcases i with ⟨⟨⟨c,d,k⟩,h⟩,b⟩
  cases k <;> cases b <;> try rfl
  rename_i o
  cases o
  · simp [column,endpointB,left,ends,finish,readAt,show_eval,endpoint]
  · rfl

inductive Ask (R : Bool → Rules r) (X : Type) where
  | probe (i : Slot R (Option X))
  | horiz (b : Option X) (i : Index)
  | grow (x : X) (i : Index) (j : Fin 3)
  | copy (x : X) (i : Index) (j : Fin 3)
  | run (i : Index) (j : Fin 3)

def requests (m : Cover (Marker R (Option X))) (v : Cover X) : Cover (Ask R X) :=
  let ij := product (finCover 17) (finCover 3)
  let h := product (labels v) (finCover 17)
  let x := product v ij
  ⟨m.both.items.map .probe ++ (h.items.map fun b => .horiz b.1 b.2) ++
    (x.items.map fun a => .grow a.1 a.2.1 a.2.2) ++
    (x.items.map fun a => .copy a.1 a.2.1 a.2.2) ++ (ij.items.map fun a => .run a.1 a.2),by
      intro a
      cases a <;> simp [m.both.complete,h.complete,x.complete,ij.complete]⟩

variable (root : Tree r) (u t : Pattern r X)

def ask : Ask R X → Expr r X × Expr r X
  | .probe i => (column t i,.quote (right i))
  | .horiz b i => (.port (.inr (b,i)),.port (.inr (b,inc i)))
  | .grow x i j =>
    let c := prev false i j
    (.cell (some x) (.quote (.ink c)) (.quote (paint c root)) (.port (.inr (some x,c.2))),
      .port (.inr (some x,i)))
  | .copy x i j => (.port (.inl (x,fromTrack .copy i j)),.port (.inl (x,true,i)))
  | .run i j =>
    let c := prev true i j
    (.cell none (.quote (.ink c)) (showAt c u) (.port (.inr (none,c.2))),.port (.inr (none,i)))

def Asked (R : Bool → Rules r) :=
  ∃ (x : DVar X → Value r X) (w : Slot R (Option X) → Value r X), ∀ i : Ask R X,
    Pair (endpoint (datum x) t) w (readAt x (ask root u t i).1) (readAt x (ask root u t i).2)

theorem two_ask (W : Rules r) : Asked root u t (table root W) ↔ TwoCalls root W u t := by
  constructor
  · rintro ⟨x,w,h⟩
    refine ⟨datum x,lists x,w,?_,fun b i => h (.horiz b i),fun x i j => h (.grow x i j),
      fun x i j => h (.copy x i j),?_⟩
    · intro s
      simpa only [ask,col_eval,readAt] using h (.probe s)
    · intro i j
      simpa only [ask,readAt,show_eval,lists] using h (.run i j)
  · rintro ⟨D,z,w,probes,h,g,c,a⟩
    let x : DVar X → Value r X := Sum.elim (fun y => D y.1 y.2) (fun y => z y.1 y.2)
    refine ⟨x,w,?_⟩
    intro i
    cases i with
    | probe s => rw [ask]; simp only [col_eval,readAt]; exact probes s
    | horiz b i => exact h b i
    | grow y i j => exact g y i j
    | copy y i j => exact c y i j
    | run i j => simp only [ask,readAt,show_eval]; exact a i j

end JCA.Designated.Tracks
