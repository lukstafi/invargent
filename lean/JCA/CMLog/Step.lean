import JCA.Repeated.StackRead
import JCA.Repeated.Parameter
import JCA.TwoRigid.Base

/- A regular test recognizes single transitions of the five-stack
   engine. The two images are the full old and new configurations. -/
namespace JCA.CMLog
open Binary Repeated.Stacks Repeated.Rigid
open Chains (Data)
open Repeated.History (T)

variable {Q A : Type}

abbrev Token (Q A : Type) := Glyph Q A ⊕ Letter Q A

def source (t : T (Glyph Q A)) : Data (Token Q A) := data Sum.inl t
def target (t : T (Letter Q A)) : Data (Token Q A) := data Sum.inr t
def config (x : Frame Q A) := target (visible x)

theorem config_inj {x y : Frame Q A} (eq : config x = config y) : x = y :=
  visible_inj (data_inj (fun _ _ e => Sum.inr.inj e) eq)

variable (E : Engine Q A) (qs : Cover Q) (as : Cover A)

def alphabet : Cover (Token Q A) where
  items := (glyphs qs as).items.map .inl ++ (letters qs as).items.map .inr
  complete t := by cases t <;> simp [(glyphs qs as).complete,(letters qs as).complete]

def image (b : Bool) : Token Q A → Data (Token Q A)
  | .inl g => target (E.image b g)
  | .inr a => .leaf (.inr a)

variable [DecidableEq Q] [DecidableEq A]

def test : TreeTest.Machine (Token Q A) (State Q A) where
  constants := alphabet qs as
  states := states qs as
  leaf := Sum.elim leaf (fun _ => .bad)
  fork := combine

def spec : TwoRigid.Spec (Token Q A) (State Q A) :=
  ⟨test qs as,.move,image E⟩

theorem test_source (t : T (Glyph Q A)) :
    (test qs as).eval (source t) = parse t := by
  induction t with
  | atom => rfl
  | pair a b ih jh =>
    change combine ((test qs as).eval (source a)) ((test qs as).eval (source b)) = _
    rw [ih,jh]
    rfl

theorem read_source (b : Bool) (t : T (Glyph Q A)) :
    (spec E qs as).project b (source t) = target (t.bind (E.image b)) := by
  induction t with
  | atom => rfl
  | pair a c ih jh =>
    change Data.fork ((spec E qs as).project b (source a)) ((spec E qs as).project b (source c)) = _
    rw [ih,jh]
    rfl

/-- A non-error state rules out all leaves from the output alphabet. -/
theorem raw {t : Data (Token Q A)} (ok : (test qs as).eval t ≠ .bad) :
    ∃ w, t = source w := by
  induction t with
  | leaf c =>
    cases c with
    | inl g => exact ⟨.atom g,rfl⟩
    | inr => exact (ok rfl).elim
  | fork a b ih jh =>
    change combine ((test qs as).eval a) ((test qs as).eval b) ≠ .bad at ok
    obtain ⟨x,rfl⟩ := ih (fun bad => ok (by rw [bad]; rfl))
    obtain ⟨y,rfl⟩ := jh (fun bad => ok (by rw [bad]; cases (test qs as).eval (source x) <;> rfl))
    exact ⟨.pair x y,rfl⟩

theorem step {t : Data (Token Q A)}
    (h : (spec E qs as).machine.eval t = (spec E qs as).accept) :
    ∃ x, (spec E qs as).project false t = config x ∧
      (spec E qs as).project true t = config (E.step x) := by
  change (test qs as).eval t = .move at h
  obtain ⟨w,rfl⟩ := raw qs as (by rw [h]; intro e; contradiction)
  rw [test_source] at h
  have ok := E.read w
  rw [h] at ok
  obtain ⟨e,xs,agree,rfl⟩ := ok
  refine ⟨extend (first e) xs,?_⟩
  rw [read_source,read_source,E.read_record,E.read_record,E.transition agree]
  exact ⟨rfl,rfl⟩

theorem record_step (x : Frame Q A) :
    ∃ t, (spec E qs as).machine.eval t = (spec E qs as).accept ∧
      (spec E qs as).project false t = config x ∧
      (spec E qs as).project true t = config (E.step x) := by
  refine ⟨source (record (heads x) (tails x)),
    (test_source _ _ _).trans (record_ok (agrees x)),?_⟩
  rw [read_source,read_source,E.read_record,E.read_record]
  rw [show E.side false (heads x) = first (heads x) from rfl,first_view]
  exact ⟨rfl,rfl⟩

end JCA.CMLog
