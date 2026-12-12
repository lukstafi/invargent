import JCA.Repeated.Writer

namespace JCA.Repeated
open Branching Binary History Size

namespace Context

variable {A X S : Type} [DecidableEq A] (ls : Cover A) (rs : Table A)
  {r : S → Nat} (P : Padding r)

def raw (t : T A) := code (catalog ls rs) (literal t)

theorem raw_pair (x y : T A) :
    raw ls rs (.pair x y) =
      suffix (catalog ls rs) 0 (.inl none) [raw ls rs x,raw ls rs y] := by
  rw [raw,code,literal,binary,encode,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem encodes {u v : X → T A} (h : Context T.pair u v) :
    RawPath (fun x => raw ls rs (u x)) (fun x => raw ls rs (v x)) := by
  induction h with
  | hole => exact .hole
  | left _ t ih => simp only [raw_pair]; exact l ih _ _ _
  | right t _ ih => simp only [raw_pair]; exact r _ ih _ _

theorem compile {u v : X → T A} (h : Context T.pair u v) :
    ∃ q : Position r Empty, ∀ x,
      q.enclose P (block ls rs P (u x)) = block ls rs P (v x) :=
  Position.ground P (map (encodes ls rs h) (padded P) (kit P).fork (fun _ _ => rfl))

end Context

namespace TapeMachine
open JCA.Repeated.Stacks

variable {S Q A : Type} {r : S → Nat} [DecidableEq Q] [DecidableEq A] (P : Padding r)
  (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A)

abbrev Tape (Q A : Type) := T (Letter (Option Q) A)

def top (t : Tape Q A) : Tape Q A :=
  .pair (.pair (.pair (.pair (.pair (.atom (.control (some M.initial))) (.atom .last))
    t) (.atom .last)) (.atom .last)) (.atom .last)

def push (t : Tape Q A) (a : A) : Tape Q A := .pair (.atom (.sym a)) t

omit [DecidableEq Q] [DecidableEq A] in
theorem reverse_tape (w : List A) :
    tape (Q := Option Q) w = w.foldl push (.atom .last) := by
  simp only [tape,pack,List.foldr_reverse]
  rfl

def embed (t : Tape Q A) :=
  Context.block (History.letters (moves qs as) (views qs as) (checks qs as))
    ((engine M).diagram.table (moves qs as) (checks qs as)) P (t.map Label.out)

theorem step (a : A) :
    ∃ q : Position r Empty, ∀ t,
      q.enclose P (embed P M qs as t) = embed P M qs as (push t a) :=
  Context.compile _ _ _ (.right _ .hole)

theorem last :
    ∃ q : Position r Empty, ∀ t,
      q.enclose P (embed P M qs as t) = embed P M qs as (top M t) :=
  Context.compile _ _ _ (.left (.left (.left (.right _ .hole) _) _) _)

/-- After fixed initialization a left-to-right pass adds just one
    fixed context for each letter. A final context wraps the result. -/
theorem stream : ∃ W : Writer A r, ∀ w, W.build P w = block P M qs as w := by
  let part := fun a => (step P M qs as a).choose
  obtain ⟨finish,ok⟩ := last P M qs as
  let W : Writer A r := ⟨embed P M qs as (.atom .last),part,finish⟩
  have scan (w : List A) (t : Tape Q A) :
      W.fold P (embed P M qs as t) w = embed P M qs as (w.foldl push t) := by
    induction w generalizing t with
    | nil => rfl
    | cons a w ih =>
      change W.fold P ((part a).enclose P (embed P M qs as t)) w =
        embed P M qs as (w.foldl push (push t a))
      rw [(step P M qs as a).choose_spec t,ih]
  refine ⟨W,fun w => ?_⟩
  change finish.enclose P (W.fold P (embed P M qs as (.atom .last)) w) =
    embed P M qs as (top M (tape w))
  rw [scan,ok,reverse_tape]

end TapeMachine
end JCA.Repeated
