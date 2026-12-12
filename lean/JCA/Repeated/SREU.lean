import JCA.Repeated.Rigid

namespace JCA.Repeated.Rigid
open Chains Binary History Sym

inductive Index where
  | moves
  | configs
  | check
  | before
  | after
  deriving DecidableEq

def goals : Cover Index :=
  ⟨[.moves,.configs,.check,.before,.after],fun i => by cases i <;> simp⟩

variable {A B U : Type} (D : Diagram A B U) (as : Cover A) (bs : Cover B)
    (us : Cover U) (a : A) (b : B)

def hypotheses : Index → List (Hyp (Sym A B U))
  | .moves => guard as raw a
  | .configs => guard bs seen b
  | .check => reduce D as us
  | .before => display D as false
  | .after => display D as true

def left (start : T B) : Index → Term (Sym A B U) Bool
  | .moves | .check | .before => .leaf (.inr false)
  | .configs => .leaf (.inr true)
  | .after => .fork (literal (data seen start)) (.leaf (.inr false))

def right : Index → Term (Sym A B U) Bool
  | .moves => .leaf (.inl (raw a))
  | .configs => .leaf (.inl (seen b))
  | .check => .leaf (.inl (chk D.good))
  | .before | .after => .leaf (.inr true)

/-- Five rigid equations over one binary constructor. Two unknowns
    represent the move history and its visible configurations. The
    rules and every right side are fixed. -/
def system (start : T B) : System Index (Sym A B U) Bool where
  goals := goals
  constants := constants as bs us
  variables := sides
  base := raw a
  rules := hypotheses D as bs us a b
  lhs := left start
  rhs := right D a b

theorem reduction (start : T B) : (∃ d, (system D as bs us a b start).Solves d) ↔ D.Shift start := by
  constructor
  · rintro ⟨d,ok⟩
    obtain ⟨x,moves⟩ := (guarded as raw a (d false)).mp (ok .moves)
    obtain ⟨y,configs⟩ := (guarded bs seen b (d true)).mp (ok .configs)
    have check : Equates (reduce D as us) (d false) (.leaf (chk D.good)) := ok .check
    have before : Equates (display D as false) (d false) (d true) := ok .before
    have after : Equates (display D as true)
        (.fork (value d (literal (data seen start))) (d false)) (d true) := ok .after
    rw [moves] at check
    rw [moves,configs] at before
    rw [evaluate,moves,configs] at after
    have l := shows D as b false before
    have r := shows D as b true after
    rw [display_data,on_data] at l
    rw [display_data,fold,display_data,on_data] at r
    exact ⟨x,(recognizes D as us _).mp check,l.trans r.symm⟩
  · rintro ⟨x,legal,shift⟩
    let y := x.bind (D.image false)
    let d (i : Bool) : Data (Sym A B U) := if i then data seen y else data raw x
    refine ⟨d,?_⟩
    intro i
    cases i with
    | moves => exact (guarded as raw a _).mpr ⟨x,rfl⟩
    | configs => exact (guarded bs seen b _).mpr ⟨y,rfl⟩
    | check => exact (recognizes D as us x).mpr legal
    | before => exact displayed D as false x
    | after =>
      change Equates (display D as true)
        (.fork (value d (literal (data seen start))) (data raw x))
          (data seen (x.bind (D.image false)))
      rw [evaluate,shift]
      exact .fork (.refl _) (displayed D as true x)

end JCA.Repeated.Rigid
