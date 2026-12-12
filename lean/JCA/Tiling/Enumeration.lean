import JCA.Tiling.Prefix

namespace JCA.Tiling
open Binary (Cover)

/-- A cover with an explicit upper bound, counting repetitions. -/
structure Bounded (X : Type) (b : Nat) extends Cover X where
  limit : items.length ≤ b

namespace Bounded
variable {X Y : Type} {a b : Nat}

def ofCover (xs : Cover X) : Bounded X xs.items.length := ⟨xs,Nat.le_refl _⟩

def loosen (xs : Bounded X a) (h : a ≤ b) : Bounded X b := ⟨xs.toCover,Nat.le_trans xs.limit h⟩

def fin (n : Nat) : Bounded (Fin n) n where
  items := List.ofFn (fun i => i)
  complete i := List.mem_ofFn.mpr ⟨i,rfl⟩
  limit := by simp

def bits : Bounded Bool 2 where
  items := [false,true]
  complete b := by cases b <;> simp
  limit := Nat.le_refl _

def map (xs : Bounded X a) (f : X → Y) (onto : ∀ y, ∃ x, f x = y) : Bounded Y a where
  items := xs.items.map f
  complete y := by
    obtain ⟨x,h⟩ := onto y
    exact List.mem_map.mpr ⟨x,xs.complete x,h⟩
  limit := by simpa using xs.limit

def sum (xs : Bounded X a) (ys : Bounded Y b) : Bounded (X ⊕ Y) (a+b) where
  toCover := xs.toCover.sum ys.toCover
  limit := by simpa [Binary.Cover.sum] using Nat.add_le_add xs.limit ys.limit

private theorem flat_bound (xs : List X) (ys : X → List Y) (h : ∀ x, (ys x).length ≤ b) :
    (xs.flatMap ys).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)

def sigma {Z : X → Type} (xs : Bounded X a) (ys : ∀ x, Bounded (Z x) b) :
    Bounded (Sigma Z) (a*b) where
  items := xs.items.flatMap (fun x => (ys x).items.map (Sigma.mk x))
  complete := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,xs.complete x,List.mem_map.mpr ⟨y,(ys x).complete y,rfl⟩⟩
  limit := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right b xs.limit)
    apply flat_bound
    intro x; simpa using (ys x).limit

def prod (xs : Bounded X a) (ys : Bounded Y b) : Bounded (X × Y) (a*b) :=
  (xs.sigma (Z := fun _ => Y) (fun _ => ys)).map (fun p => (p.1,p.2))
    (fun p => ⟨⟨p.1,p.2⟩,rfl⟩)

def restrict (xs : Bounded X a) (P : X → Prop) [DecidablePred P] : Bounded {x // P x} a where
  items := (xs.items.filter (fun x => decide (P x))).attachWith P
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  complete x := (List.mem_attachWith _ x).mpr
    (List.mem_filter.mpr ⟨xs.complete x.val,decide_eq_true x.property⟩)
  limit := by rw [List.length_attachWith]; exact Nat.le_trans (List.length_filter_le _ _) xs.limit

end Bounded

namespace Torus
open Bounded

def carries : (n : Nat) → Bounded (Carry n) (n+1)
  | 0 => {
      items := [.wrap]
      complete := by intro x; cases x; simp
      limit := Nat.le_refl _ }
  | n+1 => {
      items := .stop :: (carries n).items.map .more
      complete := by
        intro x
        cases x with
        | stop => exact List.mem_cons_self
        | more c => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨c,(carries n).complete c,rfl⟩))
      limit := by simpa using (carries n).limit }

def queries (n m : Nat) := 2*(n+1)*2 + m
def sources (n : Nat) := n + 2*(n+1)
def targets (n m : Nat) :=
  n+1 + n*2 + queries n m * (n+n+1) + queries n m * (n+n) + 2*2*(n+1)
def links (n : Nat) := n + n*2 + 2*(n+1)*2
def shapes (n m : Nat) := sources n + targets n m + links n
def pigments (n k : Nat) := sources n*(k*k) + (n+1)*k + links n*(k*k)
def equations (n m : Nat) := n + queries n m + queries n m * (n+n) + m

variable (n m : Nat)

def requests : Bounded (Request n m) (queries n m) :=
  ((((bits.prod (carries n)).prod bits)).sum (fin m)).map
    (fun x => match x with
      | .inl ((v,c),b) => .edge v c b
      | .inr i => .letter i) (by
    rintro (⟨v,c,b⟩|i)
    · exact ⟨.inl ((v,c),b),rfl⟩
    · exact ⟨.inr i,rfl⟩)

def cuts : Bounded ((q : Request n m) × q.Level) (queries n m * (n+n+1)) :=
  (requests n m).sigma fun q => (fin _).loosen (Nat.succ_le_succ q.bound)

def siblings : Bounded ((q : Request n m) × q.Index) (queries n m * (n+n)) :=
  (requests n m).sigma fun q => (fin _).loosen q.bound

def sourceList : Bounded (Source n) (sources n) :=
  ((fin n).sum (bits.prod (carries n))).map
    (fun x => match x with
      | .inl j => .rotation j
      | .inr (v,c) => .adjacent v c) (by
    rintro (j|⟨v,c⟩)
    · exact ⟨.inl j,rfl⟩
    · exact ⟨.inr (v,c),rfl⟩)

def targetList : Bounded (Target n m) (targets n m) :=
  let paths := (((fin (n+1)).sum ((fin n).prod bits)).sum (cuts n m)).sum (siblings n m)
  (paths.sum ((bits.prod bits).prod (fin (n+1)))).map
    (fun x => match x with
      | .inl (.inl (.inl (.inl j))) => .board j
      | .inl (.inl (.inl (.inr (j,b)))) => .half j b
      | .inl (.inl (.inr ⟨q,i⟩)) => .cut q i
      | .inl (.inr ⟨q,i⟩) => .sibling q i
      | .inr (b,d) => .block b d) (by
    rintro (j|⟨j,b⟩|⟨q,i⟩|⟨q,i⟩|⟨b,d⟩)
    · exact ⟨.inl (.inl (.inl (.inl j))),rfl⟩
    · exact ⟨.inl (.inl (.inl (.inr (j,b)))),rfl⟩
    · exact ⟨.inl (.inl (.inr ⟨q,i⟩)),rfl⟩
    · exact ⟨.inl (.inr ⟨q,i⟩),rfl⟩
    · exact ⟨.inr (b,d),rfl⟩)

def linkList : Bounded (Link n) (links n) :=
  (((fin n).sum ((fin n).prod bits)).sum ((bits.prod (carries n)).prod bits)).map
    (fun x => match x with
      | .inl (.inl j) => .expand j
      | .inl (.inr (j,b)) => .project j b
      | .inr ((v,c),b) => .compare v c b) (by
    rintro (j|⟨j,b⟩|⟨v,c,b⟩)
    · exact ⟨.inl (.inl j),rfl⟩
    · exact ⟨.inl (.inr (j,b)),rfl⟩
    · exact ⟨.inr ((v,c),b),rfl⟩)

def shapeList : Bounded (ArrayId (Source n) (Target n m) (Link n)) (shapes n m) :=
  (((sourceList n).sum (targetList n m)).sum (linkList n)).map
    (fun x => match x with
      | .inl (.inl s) => .source s
      | .inl (.inr t) => .target t
      | .inr e => .privateCopy e) (by
    rintro (s|t|e)
    · exact ⟨.inl (.inl s),rfl⟩
    · exact ⟨.inl (.inr t),rfl⟩
    · exact ⟨.inr e,rfl⟩)

variable {m} {B : Type} (D : Domino B m) (tiles : Cover B)

def inkList : Bounded (Color (Source n) (Link n) (Fin (n+1)) (B×B) B)
    (pigments n tiles.items.length) :=
  let t := ofCover tiles
  let pairs := t.prod t
  ((((sourceList n).prod pairs).sum ((fin (n+1)).prod t)).sum ((linkList n).prod pairs)).map
    (fun x => match x with
      | .inl (.inl (s,a)) => .source s a
      | .inl (.inr (c,b)) => .target c b
      | .inr (e,a) => .privateCopy e a) (by
    rintro (⟨s,a⟩|⟨c,b⟩|⟨e,a⟩)
    · exact ⟨.inl (.inl (s,a)),rfl⟩
    · exact ⟨.inl (.inr (c,b)),rfl⟩
    · exact ⟨.inr (e,a),rfl⟩)

def factId {p q} (h : Fact n D p q) : (net n D).FactId (Fact n D) := ⟨(p,q),h⟩

def factList : Bounded ((net n D).FactId (Fact n D)) (equations n m) :=
  ((((fin n).sum (requests n m)).sum (siblings n m)).sum (fin m)).map
    (fun x => match x with
      | .inl (.inl (.inl j)) => factId n D (.halves j)
      | .inl (.inl (.inr q)) => factId n D (.start q)
      | .inl (.inr ⟨q,i⟩) => factId n D (.split q i)
      | .inr i => factId n D (.initial i)) (by
    rintro ⟨⟨p,q⟩,h⟩
    change Fact n D p q at h
    cases h with
    | halves j => exact ⟨.inl (.inl (.inl j)),rfl⟩
    | start q => exact ⟨.inl (.inl (.inr q)),rfl⟩
    | split q i => exact ⟨.inl (.inr ⟨q,i⟩),rfl⟩
    | initial i => exact ⟨.inr i,rfl⟩)

end Torus
end JCA.Tiling
