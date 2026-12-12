import InvarGenT.Shared.RunTyping

namespace InvarGenT.Runtime.Shared.Run

def staged : Run where
  domain n k := 6 ≤ n ∧ OpeningClosure.stagedDomain n k
  post := OpeningClosure.stagedPost
  base := -5

def fixed (d : Run) (n : Int) (p : Int × Int) := p.1 = n ∧ d.domain n p.2

def probe (n : Int) (last : Bool) (r : Int) :=
  (n,OpeningClosure.clip n (if last then r else r+3))

def proposals (d : Run) (n : Int) :=
  d.family.rules (d.fixed n) (n,1) (probe n)

open OpeningClosure in
theorem schedule {n : Int} (width : 6 ≤ n) :
    Trace (staged.proposals n) [false,true] 2 [true,false] := by
  obtain ⟨first,_,second,_,_⟩ := two_rounds n width
  have early : (staged.proposals n).enabled [] false := by
    rintro r ⟨⟨_,post⟩,_⟩
    exact ⟨rfl,width,first r post⟩
  have later : (staged.proposals n).enabled [false] true := by
    rintro r ⟨⟨_,base⟩,old⟩
    obtain ⟨_,post⟩ := old false (.head _)
    exact ⟨rfl,width,second r base post⟩
  have priorRound : Trace (staged.proposals n) [false,true] 1 [false] :=
    .step (batch := [false]) .start (by simp [early]) (by decide)
  exact .step (batch := [true]) priorRound (by simp [later]) (by decide)

open OpeningClosure in
theorem pending {n : Int} (width : 6 ≤ n) :
    ¬(staged.proposals n).enabled [] true := by
  obtain ⟨_,⟨base,no⟩,_⟩ := two_rounds n width
  intro ready
  exact no (ready 3 ⟨⟨(),base⟩,by simp⟩).2.2

open OpeningClosure in
theorem excludes {n r : Int} (width : 6 ≤ n)
    (ok : (staged.proposals n).possible [true,false] r) : r = -5 := by
  obtain ⟨_,_,_,_,force⟩ := two_rounds n width
  exact force r ok.1.choose_spec (ok.2 false (by simp)).choose_spec
    (ok.2 true (by simp)).choose_spec

theorem staged_typing (inv : Invariant) (Γ : Env) (n k : Int) (ok : staged.domain n k) :
    Judgment inv .shared true (Γ.push 0 staged.scheme) staged.rhs (staged.arrow n k) := by
  obtain ⟨width,domain⟩ := ok
  have base : staged.post n k (-5) := by
    change OpeningClosure.stagedPost n k (-5)
    unfold OpeningClosure.stagedDomain at domain
    unfold OpeningClosure.stagedPost
    omega
  have allowed : staged.fixed n (n,1) := ⟨rfl,width,by unfold OpeningClosure.stagedDomain; omega⟩
  refine staged.definition base (staged.family.licensed_opening allowed (schedule width) ?_ ?_)
  · rintro ⟨_,j⟩ ⟨eq,h⟩
    simp only at eq
    subst n
    exact staged.prior_ok h
  · intro r possible
    obtain rfl := excludes width possible
    exact staged.guard_safe base (by omega)

theorem staged_program (inv : Invariant) (Γ : Env) {n k : Int} (ok : staged.domain n k)
    {a : Expr} (arg : Judgment inv .shared false (Γ.push 0 staged.scheme) a depth) :
    Judgment inv .shared false Γ (staged.program n a) (staged.result n k) :=
  staged.run (staged_typing inv Γ) ok arg

end InvarGenT.Runtime.Shared.Run
