import JCA.RigidBits.Code

namespace JCA.RigidBits.Tiny
open Turing Turing.Diagonal DAG

def compile (p : Program) : Code where
  front := front p.machine p.statesCover p.alphabet
  back := back p.machine p.statesCover p.alphabet
  block b := block p.machine p.statesCover p.alphabet (letter p.extra b)
  unique := by
    intro a b s t e
    have h := block_prefix p.machine p.statesCover p.alphabet
      (a := letter p.extra a) (b := letter p.extra b) (s := s) (t := t) e
    exact ⟨(distinct ..).mp h.1,h.2⟩

theorem output (p : Program) (w : Bits) :
    (compile p).apply w = target p.machine p.statesCover p.alphabet (p.word w) := by
  rw [factorization,Program.word,← List.map_reverse,List.flatMap_map]
  rfl

theorem diagonal (p : Program) : (compile p).apply p.encode = reduce p := output p _

theorem accepts (p : Program) (w : Bits) : Yes ((compile p).apply w) ↔ p.Accepts w := by
  rw [output,target_iff]
  rfl

theorem unrestricted_accepts (p : Program) (w : Bits) :
    RigidBits.Yes ((compile p).apply w) ↔ p.Accepts w := by
  rw [output,target_unrestricted]
  rfl

theorem search_accepts (p : Program) (w : Bits) :
    (∃ k, (seek ((compile p).apply w) k).isSome = true) ↔ p.Accepts w :=
  (search_iff _).trans (accepts p w)

theorem inverse (p : Program) (w : Bits) :
    (compile p).decode (target p.machine p.statesCover p.alphabet (p.word w)) = some w :=
  (Code.decode_iff ..).mpr (output p w).symm

/-- Every binary language recognized by a Turing program is the inverse
    image of the same two-equation language. Only the four fixed bit
    strings in the code depend on the recognizing program. -/
theorem universal (L : Bits → Prop) (h : ∃ p : Program, p.Language L) :
    ∃ c : Code, ∀ w, Yes (c.apply w) ↔ L w := by
  obtain ⟨p,h⟩ := h
  exact ⟨compile p,fun w => (accepts p w).trans (h w)⟩

theorem universal_general (L : Bits → Prop) (h : ∃ p : Program, p.Language L) :
    ∃ c : Code, ∀ w, RigidBits.Yes (c.apply w) ↔ L w := by
  obtain ⟨p,h⟩ := h
  exact ⟨compile p,fun w => (unrestricted_accepts p w).trans (h w)⟩

end JCA.RigidBits.Tiny
