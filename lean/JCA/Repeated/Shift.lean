import JCA.Repeated.Agreement

namespace JCA.Repeated.History.Diagram
open T Binary Label Branching LinearExamples

variable {A B U : Type} (D : Diagram A B U)
  (a : Cover A) (b : Cover B) (u : Cover U)

abbrev Goal (A B U : Type) := Expr (Label A B U) (Fin 6)

def bundle (s t v w x y z l r : Expr A B) :=
  binary (binary (binary s t) (binary v w)) (binary (binary x y) (binary z (binary l r)))

/-- The new source has six unknowns. Of its nine components only
    this last one depends on the initial configuration. -/
def first (start : T B) : Goal A B U :=
  bundle (.hole 0) (.hole 1) (.hole 2) (.hole 0) (.hole 2) (.hole 1) (.hole 2) (.hole 0)
    (binary (literal (start.map out)) (.hole 1))

def second : Goal A B U :=
  bundle (literal (atom (state (some false) D.good))) (literal (atom (state (some true) D.good)))
    (literal (atom (state none D.good)))
    (.hole 3) (.hole 3) (.hole 4) (.hole 4) (.hole 5) (.hole 5)

theorem read_goals (start : T B) (d : Fin 6 → Point A B U) :
    Goes (D.table a u) (read d (first start)) (read d D.second) ↔
    D.Agreement a u start (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) := by
  simp only [first,second,bundle,read_binary,read_literal,pair_iff (D.safe a u),Agreement,and_assoc]
  rfl

variable [DecidableEq A] [DecidableEq B] [DecidableEq U]

def system := rules (letters a b u) (state none D.good) (D.table a u)

def six {X : Type} (x y z l r w : X) (i : Fin 6) : X :=
  match i.val with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => l
  | 4 => r
  | _ => w

theorem source (base : A) (start : T B) :
    (D.system a b u).Possible (first start) D.second ↔ D.Shift start := by
  rw [system,possible]
  constructor
  · rintro ⟨d,path⟩
    exact D.recover a u base ((D.read_goals a u start d).mp path)
  · intro h
    obtain ⟨x,y,z,l,r,w,ok⟩ := D.witness a u h
    exact ⟨six x y z l r w,(D.read_goals a u _ _).mpr ok⟩

def width := (D.table a u).length + (D.table a u).length + 1

variable {S : Type} {rank : S → Nat} (P : Padding rank)

def question (start : T B) := (D.system a b u).row P (first start) D.second

theorem fixed_premise (start start' : T B) :
    (D.question a b u P start).premise = (D.question a b u P start').premise := rfl

theorem reduction (base : A) (start : T B) :
    Prefix (U := Repeated.U 6 (D.width a u))
      (D.question a b u P start).premise (D.question a b u P start).conclusion
      [(D.system a b u).fixed P 6] ↔ D.Shift start :=
  ((D.system a b u).reduction P _ _).trans (D.source a b u base start)

end JCA.Repeated.History.Diagram
