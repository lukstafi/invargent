import JCA.Unary.Bits
import JCA.Unary.Bound

namespace JCA.Unary
variable {A X : Type}

def checkLengths (s : System A X) (l : X → Nat) :=
  s.all fun p => length l p.1 == length l p.2

theorem checkLengths_iff (s : System A X) (l : X → Nat) :
    checkLengths s l ↔ Balanced s l := by
  simp [checkLengths,List.all_eq_true,Balanced]

def instantiate (s : System A X) (l : X → Nat) : X → List A :=
  match first s with
  | none => fun _ => []
  | some a => words a l

theorem instantiate_solves [Subsingleton A] {s : System A X} {l}
    (h : Balanced s l) : Solves s (instantiate s l) := by
  unfold instantiate
  split
  · exact no_literals (by assumption)
  · exact (words_iff _ _ _).mpr h

namespace Bits
variable [DecidableEq X]

def size (s : System A X) := (symbols s).length

def budget (s : System A X) := size s * (support s).length

theorem quadratic (s : System A X) : budget s ≤ size s ^ 2 := by
  rw [budget,Nat.pow_two]
  exact Nat.mul_le_mul_left _ (collect_length (symbols s))

def decode (s : System A X) (bs : List Bool) (x : X) :=
  row (size s) bs ((support s).idxOf x)

def certificate (s : System A X) (l : X → Nat) :=
  encode (size s) l (support s)

theorem recovered {s : System A X} {l : X → Nat} (fits : ∀ x ∈ support s, l x < 2 ^ size s)
    {x} (mem : (Sum.inr x : A ⊕ X) ∈ symbols s) :
    decode s (certificate s l) x = l x :=
  row_at (get_index (mem_collect.mpr mem)) (fits x (mem_collect.mpr mem))

/-- Check length equations directly in binary. No word is expanded. -/
def check (s : System A X) (bs : List Bool) :=
  bs.length == budget s && checkLengths s (decode s bs)

theorem check_iff (s : System A X) (bs : List Bool) :
    check s bs ↔ bs.length = budget s ∧ Balanced s (decode s bs) := by
  simp [check,checkLengths_iff]

theorem sound [Subsingleton A] {s : System A X} {bs} (ok : check s bs) :
    Solves s (instantiate s (decode s bs)) :=
  instantiate_solves ((check_iff _ _).mp ok).2

theorem accepts {s : System A X} {l : X → Nat} (h : Balanced s l)
    (fits : ∀ x ∈ support s, l x < 2 ^ size s) : check s (certificate s l) := by
  apply (check_iff _ _).mpr
  refine ⟨encoded_length ..,?_⟩
  intro p hp
  rw [Small.agree (w := p.1) (b := l) (fun _ m =>
        recovered fits (List.mem_flatMap.mpr ⟨p,hp,List.mem_append_left _ m⟩)),
      Small.agree (w := p.2) (b := l) (fun _ m =>
        recovered fits (List.mem_flatMap.mpr ⟨p,hp,List.mem_append_right _ m⟩))]
  exact h _ hp

theorem complete {s : System A X} (yes : Sat s) :
    ∃ bs, bs.length ≤ size s ^ 2 ∧ check s bs := by
  obtain ⟨σ,ok⟩ := yes
  obtain ⟨l,h,fits⟩ := (Small.bounded_iff s).mp ⟨_,balanced ok⟩
  have verified := accepts h (fun x _ => fits x)
  exact ⟨_,((check_iff _ _).mp verified).1.symm ▸ quadratic s,verified⟩

theorem exact [Subsingleton A] (s : System A X) :
    Sat s ↔ ∃ bs, bs.length ≤ size s ^ 2 ∧ check s bs :=
  ⟨complete,fun ⟨_,_,ok⟩ => ⟨_,sound ok⟩⟩

end Bits
end JCA.Unary
