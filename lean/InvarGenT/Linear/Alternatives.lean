import InvarGenT.Linear.Pieces

namespace InvarGenT.Linear
open Indexed

structure Alternative where
  guard : Rows
  fact : Option Rows
deriving Repr

namespace Alternative

def holdsAt (ρ : Val) (P : Prop) (c : Alternative) :=
  Satisfies ρ c.guard ∧ ∀ rs, c.fact = some rs → (Satisfies ρ rs ↔ P)

def combine (eq : Bool) (a b : Piece) : Alternative :=
  ⟨a.guard ++ b.guard,
   match a.value,b.value with
   | some x,some y => if eq then some [y.sub x,x.sub y] else some [y.sub x]
   | _,_ => none⟩

theorem combine_ok {ρ : Val} {m n : Int} {a b : Piece}
    (ha : a.Represents ρ m) (hb : b.Represents ρ n) (eq : Bool) :
    (combine eq a b).holdsAt ρ (if eq then m = n else m ≤ n) := by
  refine ⟨(append_sat ..).mpr ⟨ha.1,hb.1⟩,?_⟩
  intro rs e
  simp only [combine] at e
  split at e
  · rename_i x y ex ey
    have hx := ha.2 x ex
    have hy := hb.2 y ey
    cases eq <;> cases e <;> simp [Satisfies,Row.Holds,hx,hy] <;> omega
  · contradiction

def cross (eq : Bool) (a b : Indexed.Num) :=
  let left := Piece.expand a
  let right := Piece.expand b
  left.flatMap fun x => right.map fun y => combine eq x y

theorem cross_ok (ρ : Val) (eq : Bool) (a b : Indexed.Num) :
    ∃ c ∈ cross eq a b, holdsAt ρ (if eq then val ρ a = val ρ b else val ρ a ≤ val ρ b) c := by
  obtain ⟨x,mx,hx⟩ := Piece.covers ρ a
  obtain ⟨y,my,hy⟩ := Piece.covers ρ b
  exact ⟨_,List.mem_flatMap.mpr ⟨x,mx,List.mem_map.mpr ⟨y,my,rfl⟩⟩,combine_ok hx hy eq⟩

def casesOf : Atom → List Alternative
  | .eq a b => cross true a b
  | .le a b => cross false a b

theorem covers (ρ : Val) (a : Atom) :
    ∃ c ∈ casesOf a, holdsAt ρ (holds ρ a) c := by
  cases a with
  | eq a b => exact cross_ok ρ true a b
  | le a b => exact cross_ok ρ false a b

def premise (c : Alternative) := c.guard ++ c.fact.getD []

theorem premise_holds {ρ : Val} {P : Prop} {c : Alternative} (h : c.holdsAt ρ P)
    (hp : P) : Satisfies ρ c.premise := by
  rw [premise,append_sat]
  refine ⟨h.1,?_⟩
  cases e : c.fact with
  | some rs => exact (h.2 rs e).mpr hp
  | none => simp [Satisfies]

def proveCase (rs : Rows) (c : Alternative) :=
  match c.fact with
  | some goals => goals.all (proveRow (c.guard ++ rs))
  | none => refute 64 32 (c.guard ++ rs)

theorem proveCase_sound {ρ : Val} {rs : Rows} {P : Prop} {c : Alternative}
    (test : proveCase rs c) (ok : Satisfies ρ rs) (hc : c.holdsAt ρ P) : P := by
  have good := (append_sat ..).mpr ⟨hc.1,ok⟩
  unfold proveCase at test
  split at test
  · rename_i goals eq
    exact (hc.2 _ eq).mp (fun _ m => proveRow_sound (List.all_eq_true.mp test _ m) good)
  · exact (refute_sound test good).elim

def check (rs : Rows) (a : Atom) := (casesOf a).all (proveCase rs)

theorem check_sound {ρ : Val} {rs : Rows} {a : Atom} (h : check rs a)
    (ok : Satisfies ρ rs) : holds ρ a := by
  obtain ⟨c,m,hc⟩ := covers ρ a
  exact proveCase_sound (List.all_eq_true.mp h c m) ok hc

/-- Expanding all the premises can cause exponential growth. Merging
    the branches to the unsplit affine premises weakens the available facts. -/
def paths : List Atom → List Rows
  | [] => [[]]
  | a :: ps =>
    let current := casesOf a
    let tail := paths ps
    if current.length * tail.length ≤ 128 then
      current.flatMap (fun c => tail.map (c.premise ++ ·))
    else [collect (a :: ps)]

theorem paths_cover {ρ : Val} {ps : List Atom} (h : allHold ρ ps) :
    ∃ rs ∈ paths ps, Satisfies ρ rs := by
  induction ps with
  | nil => exact ⟨_,.head _,by simp [Satisfies]⟩
  | cons a ps ih =>
    simp only [paths]
    split
    · obtain ⟨c,m,hc⟩ := covers ρ a
      obtain ⟨rs,r,s⟩ := ih (fun _ k => h _ (.tail _ k))
      exact ⟨_,List.mem_flatMap.mpr ⟨c,m,List.mem_map.mpr ⟨rs,r,rfl⟩⟩,
        (append_sat ..).mpr ⟨premise_holds hc (h _ (.head _)),s⟩⟩
    · exact ⟨_,.head _,collect_holds h⟩

end Alternative
end InvarGenT.Linear
