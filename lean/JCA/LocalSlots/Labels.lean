import JCA.LocalSlots.Transport

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

theorem lookup [DecidableEq X] (xs : List X) (x : X) (h : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    by_cases same : x = y
    · subst y; simp
    have ne : (y == x) = false := by simpa using Ne.symm same
    simp [List.idxOf_cons,ne,ih ((List.mem_cons.mp h).resolve_left same)]

variable [DecidableEq H]

def label (xs : List H) (p : Pattern r H) : Pattern r Nat :=
  p.sub (fun z => hole (xs.idxOf z))

def norm (p : Pattern r H) := label p.vars p

theorem matches_norm {T : Type} {k : T → Nat} (a : Tree k) (F : Frames r k)
    (p : Pattern r H) (g : Tree k) :
    Matches (F.term (norm p)) g ↔ Matches (F.term p) g := by
  simp only [Matches,norm,label,← Frames.sub_term,eval_sub,Frames.term,eval]
  constructor
  · rintro ⟨θ,h⟩
    exact ⟨_,h⟩
  · rintro ⟨θ,rfl⟩
    refine ⟨fun j => (p.vars[j]?.map θ).getD a,congr_eval _ ?_⟩
    intro z o
    dsimp only
    rw [lookup _ _ ((mem_vars ..).mpr (F.occurs_of_term o))]
    rfl

/-- When naming a whole answer, use one list across the entire tuple,
    including repeated occurrences in different slots. -/
def numbered (xs : Roster X) (q : X → Pattern r H) :=
  fun x => label (xs.items.flatMap (fun v => (q v).vars)) (q x)

theorem numbered_eq (xs : Roster X) (a : Tree r) (q : X → Pattern r H) :
    inst (numbered xs q) = inst q := by
  funext g
  apply propext
  simp only [inst,numbered,label,eval_sub,eval]
  constructor
  · rintro ⟨θ,e⟩
    exact ⟨_,e⟩
  · rintro ⟨θ,h⟩
    let l := xs.items.flatMap (fun v => (q v).vars)
    refine ⟨fun j => (l[j]?.map θ).getD a,fun x => (h x).trans (congr_eval _ ?_)⟩
    intro z o
    have mem : z ∈ l := List.mem_flatMap.mpr ⟨x,xs.complete _,(mem_vars ..).mpr o⟩
    change θ z = (l[l.idxOf z]?.map θ).getD a
    rw [lookup l z mem]
    rfl

theorem number_accept (P : Program r X) {q : X → P.Term H} (ok : Restricted.Accept P q) :
    Restricted.Accept P (numbered P.xs q) := by
  unfold Restricted.Accept Restricted.Row
  rw [numbered_eq _ P.R]
  exact ok

end JCA.LocalSlots
