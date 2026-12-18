import JCA.Designated.Asks

namespace JCA.Designated.Tracks
open JCA.Binary (Cover)

/-- A source node has an extra first child for its shade. -/
inductive Ordinary (S B : Type) where
  | ink (c : Shade)
  | stop (b : B) (c : Shade)
  | ctor (g : S)
  | cell (b : B)
  | junk

variable {S B X Y : Type} {r : S → Nat} {R : Bool → Rules r}

def ordinary (s : Cover S) (b : Cover B) : Cover (Ordinary S B) :=
  let z := product b (⟨shades,all_shades⟩ : Cover Shade)
  ⟨.junk :: (shades.map .ink ++ (z.items.map fun t => .stop t.1 t.2) ++
    s.items.map .ctor ++ b.items.map .cell),by
      intro i; cases i <;> simp [all_shades,z.complete,s.complete,b.complete]⟩

def arity (r : S → Nat) : Ordinary S B → Nat
  | .ctor g => r g + 1
  | .cell _ => 3
  | _ => 0

abbrev Letter (R : Bool → Rules r) (B : Type) := Marker R B ⊕ Ordinary S B

def native (R : Bool → Rules r) (B : Type) : Letter R B → Nat :=
  Sum.elim (fun _ => 0) (arity r)

def three {A : Type} (u x z : A) (i : Fin 3) : A :=
  if i.val = 0 then u else if i.val = 1 then x else z

noncomputable section
open Classical
variable (R)

def encodeRaw : Raw r B → Tree (native R B)
  | .mark c d k => if h : Enabled R ⟨c,d,k⟩ then .node (.inl ⟨⟨c,d,k⟩,h⟩) Fin.elim0
    else .node (.inr .junk) Fin.elim0
  | .ink c => .node (.inr (.ink c)) Fin.elim0
  | .stop b c => .node (.inr (.stop b c)) Fin.elim0
  | .junk => .node (.inr .junk) Fin.elim0
  | .ctor g a xs => .node (.inr (.ctor g))
      (Fin.cases (encodeRaw a) fun i => encodeRaw (xs i))
  | .cell b a x z => .node (.inr (.cell b)) (three (encodeRaw a) (encodeRaw x) (encodeRaw z))

def encodeB (n : X → Y) : Body r B X → Pattern (native R B) Y
  | .port x => .hole (n x)
  | .quote t => Pattern.lift (encodeRaw R t)
  | .ctor g a xs => .node (.inr (.ctor g))
      (Fin.cases (encodeB n a) fun i => encodeB n (xs i))
  | .cell b a x z => .node (.inr (.cell b)) (three (encodeB n a) (encodeB n x) (encodeB n z))

variable {R}

theorem encode_eval {n : X → Y} {v : Y → Tree (native R B)} {x : X → Raw r B}
    (h : ∀ i, v (n i) = encodeRaw R (x i)) (b : Body r B X) :
    (encodeB R n b).eval v = encodeRaw R (readAt x b) := by
  induction b with
  | port i => exact h i
  | quote => simp [encodeB,readAt]
  | ctor g a xs ia ih =>
    rw [encodeB,Pattern.eval,readAt,encodeRaw]
    congr 1; funext i
    change Fin (r g + 1) at i
    cases i using Fin.cases with
    | zero => exact ia
    | succ j => exact ih j
  | cell b a x z ia ix iz =>
    rw [encodeB,Pattern.eval,readAt,encodeRaw]
    congr 1; funext i; unfold three; split
    · exact ia
    · split <;> assumption

def raw : Tree (native R B) → Raw r B
  | .node (.inl i) _ => .mark i.val.src i.val.dst i.val.stamp
  | .node (.inr (.ink c)) _ => .ink c
  | .node (.inr (.stop b c)) _ => .stop b c
  | .node (.inr .junk) _ => .junk
  | .node (.inr (.ctor g)) xs => .ctor g (raw (xs ⟨0,Nat.zero_lt_succ _⟩)) (fun i => raw (xs i.succ))
  | .node (.inr (.cell b)) xs => .cell b (raw (xs ⟨0,Nat.zero_lt_succ _⟩)) (raw (xs (1 : Fin 3))) (raw (xs (2 : Fin 3)))

def backB (n : Y → X) : Pattern (native R B) Y → Body r B X
  | .hole i => .port (n i)
  | .node (.inl i) _ => .quote (.mark i.val.src i.val.dst i.val.stamp)
  | .node (.inr (.ink c)) _ => .quote (.ink c)
  | .node (.inr (.stop b c)) _ => .quote (.stop b c)
  | .node (.inr .junk) _ => .quote .junk
  | .node (.inr (.ctor g)) xs => .ctor g (backB n (xs ⟨0,Nat.zero_lt_succ _⟩)) (fun i => backB n (xs i.succ))
  | .node (.inr (.cell b)) xs => .cell b (backB n (xs ⟨0,Nat.zero_lt_succ _⟩)) (backB n (xs (1 : Fin 3))) (backB n (xs (2 : Fin 3)))

theorem back_eval {n : Y → X} {v : Y → Tree (native R B)} {x : X → Raw r B}
    (h : ∀ i, x (n i) = raw (v i)) (b : Pattern (native R B) Y) :
    readAt x (backB n b) = raw (b.eval v) := by
  induction b with
  | hole i => exact h i
  | node g args ih =>
    cases g with
    | inl => rfl
    | inr g =>
      cases g with
      | ctor =>
        rw [backB,readAt,Pattern.eval,raw,ih]
        exact congrArg _ (funext fun i => ih i.succ)
      | cell => rw [backB,readAt,Pattern.eval,raw,ih,ih,ih]
      | _ => rfl

theorem raw_code (t : Raw r B) : raw (encodeRaw R t) = scrub (Enabled R) t := by
  induction t with
  | mark c d k =>
    rw [encodeRaw,scrub]
    split <;> rfl
  | ctor g a xs ia ih =>
    rw [encodeRaw,raw,scrub]
    change Raw.ctor g (raw (encodeRaw R a)) (fun i => raw (encodeRaw R (xs i))) = _
    rw [ia]; exact congrArg _ (funext ih)
  | cell b a x z ia ix iz =>
    rw [encodeRaw,raw,scrub]
    change Raw.cell b (raw (encodeRaw R a)) (raw (encodeRaw R x)) (raw (encodeRaw R z)) = _
    rw [ia,ix,iz]
  | _ => rfl

theorem clean_eval (n : X → Y) (v : Y → Tree (native R B)) (b : Body r B X) :
    raw ((encodeB R n b).eval v) = readAt (fun i => raw (v (n i))) (trim (Enabled R) b) := by
  induction b with
  | port => rfl
  | quote => simp [encodeB,raw_code,trim,readAt]
  | ctor g a xs ia ih =>
    rw [encodeB,Pattern.eval,raw,trim,readAt]
    change Raw.ctor g (raw ((encodeB R n a).eval v))
      (fun i => raw ((encodeB R n (xs i)).eval v)) = _
    rw [ia]; exact congrArg _ (funext ih)
  | cell b a x z ia ix iz =>
    rw [encodeB,Pattern.eval,raw,trim,readAt]
    change Raw.cell b (raw ((encodeB R n a).eval v)) (raw ((encodeB R n x).eval v))
      (raw ((encodeB R n z).eval v)) = _
    rw [ia,ix,iz]

theorem trim_show (c : Shade) (t : Pattern r X) :
    trim (Enabled R) (showAt c t) = showAt c t := by
  induction t with
  | hole => rfl
  | node g args ih =>
    rw [showAt,trim]; exact congrArg _ (funext ih)

theorem trim_col (t : Pattern r X) (i : Slot R (Option X)) :
    trim (Enabled R) (column t i) = column t i := by
  rcases i with ⟨⟨⟨c,d,k⟩,h⟩,b⟩
  cases k <;> cases b <;> try rfl
  · simp [column,trim,scrub_paint]
  · simp [column,trim,scrub_paint]
  · rename_i o
    cases o <;> simp [column,trim,endpointB,trim_show,scrub]

theorem trim_ask (root : Tree r) (u t : Pattern r X) (i : Ask R X) :
    trim (Enabled R) (ask root u t i).1 = (ask root u t i).1 ∧
    trim (Enabled R) (ask root u t i).2 = (ask root u t i).2 := by
  cases i with
  | probe i =>
    exact ⟨trim_col t i,by simp [ask,right,trim,scrub,i.1.property]⟩
  | _ => simp [ask,trim,scrub,trim_show,scrub_paint]

end
end JCA.Designated.Tracks
