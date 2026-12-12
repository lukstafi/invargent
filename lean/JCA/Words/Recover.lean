import JCA.Words.Rows
import JCA.Words.Auxiliary

namespace JCA.Words
open Pattern

variable {S X H : Type} {rank : S → Nat}

def controls (x : X) : List (Row A X) :=
  [.grow x false,.pin x false,.grow x true,.pin x true,.sync x]

namespace Signature
variable (s : Signature rank)

/-- Both copies carry the same word, at independent parameters. -/
def model (σ : X → List (Letter rank)) (m : Bool → H) : Wire X → Pattern rank H
  | .marker b => .hole (m b)
  | .word x b => spell (σ x) (.hole (m b))
  | .aux x _ => lift (applyWord (σ x) s.base)

end Signature

namespace Row
variable {s : Signature rank} {P : Wire X → Pattern rank H}

theorem split_witness (b : Bool) (h : Works s P (.split b)) :
    ∃ θ, (P (.marker b)).eval θ = s.base ∧ (P (.marker (!b))).eval θ = s.tip := by
  simpa [premise,Holds,values,Pattern.eval] using h.1

theorem markers (ok : ∀ b, Works s P (.split b)) :
    ∃ m : Bool → H, m false ≠ m true ∧ ∀ b, P (.marker b) = .hole (m b) := by
  obtain ⟨θ,fst,snd⟩ := split_witness false (ok _)
  obtain ⟨φ,third,fourth⟩ := split_witness true (ok _)
  obtain ⟨p,hp⟩ := s.bare fst fourth
  obtain ⟨q,hq⟩ := s.bare third snd
  refine ⟨(fun b => if b then q else p),?_,fun b => ?_⟩
  · intro eq
    change p = q at eq
    change (P (.marker true)).eval θ = s.tip at snd
    rw [hp,eq] at fst
    rw [hq] at snd
    exact s.distinct (fst.symm.trans snd)
  · cases b <;> assumption

theorem read_side (mono : ∀ a, rank a ≤ 1) {x : X} (b : Bool) {p : H}
    (bare : P (.marker b) = .hole p)
    (ch : Works s P (.grow x b)) (hold : Works s P (.pin x b)) :
    ∃ u, P (.word x b) = spell u (.hole p) ∧ P (.aux x b) = lift (applyWord u s.base) := by
  have grow := ch.1
  simp [premise,Holds,values,bare,Pattern.eval] at grow
  simp [Works,premise,result,Holds,values,bare,Pattern.eval] at hold
  have occursP := s.forced grow hold.1 hold.2
  obtain ⟨w,eq⟩ := chain mono occursP
  simp only [eq,eval_spell,Pattern.eval] at hold
  exact ⟨w,eq,s.auxiliary mono hold.1 hold.2⟩

theorem read_both (mono : ∀ a, rank a ≤ 1) {x : X} (m : Bool → H)
    (bare : ∀ b, P (.marker b) = .hole (m b))
    (ok : ∀ r ∈ controls x, Works s P r) :
    ∃ u, ∀ b, P (.word x b) = spell u (.hole (m b)) ∧
      P (.aux x b) = lift (applyWord u s.base) := by
  obtain ⟨u,lo⟩ := read_side mono false (bare _) (ok (.grow x false) (by simp [controls]))
    (ok _ (by simp [controls]))
  obtain ⟨v,hi⟩ := read_side mono true (bare _) (ok (.grow x true) (by simp [controls]))
    (ok _ (by simp [controls]))
  have sync := (ok (.sync x) (by simp [controls])).2 (fun _ => s.base)
  simp [premise,result,Holds,values,bare,lo.1,hi.1,Pattern.eval] at sync
  obtain rfl := right_cancel s.base sync
  exact ⟨u,fun b => by cases b <;> assumption⟩

theorem recover (mono : ∀ a, rank a ≤ 1)
    (split : ∀ b, Works s P (.split b))
    (ok : ∀ x, ∀ r ∈ controls x, Works s P r) :
    ∃ m : Bool → H, m false ≠ m true ∧ ∃ σ, P = s.model σ m := by
  obtain ⟨m,diff,bare⟩ := markers split
  have words (x) := read_both mono m bare (ok x)
  refine ⟨m,diff,fun x => (words x).choose,?_⟩
  funext w
  cases w with
  | marker b => exact bare b
  | word x b => exact ((words x).choose_spec b).1
  | aux x b => exact ((words x).choose_spec b).2

end Row
end JCA.Words
