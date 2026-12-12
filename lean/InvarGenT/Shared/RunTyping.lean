import InvarGenT.Shared.Run

namespace InvarGenT.Runtime.Shared.Run

variable (d : Run) {inv : Invariant} {mode : Mode} {c : Bool} {Γ : Env} {n k r : Int}

theorem guard_safe (post : d.post n k (-5)) (exclude : ¬(1 ≤ r ∧ r ≤ n)) :
    Judgment inv mode c ((d.scopedEnv Γ n).extend [(3,.int r)]) d.consume (d.result n k) := by
  refine .app (s := .int r) (.abs ?_) (.var rfl)
  intro i
  refine .arm (.inr (.wild _)) ?_
  intro Δ bind _
  cases bind
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with eq | eq <;> subst i
  · let a : Fin (arity 0) → Int := fun j => if j.val = 0 then 1 else r
    let b : Fin (arity 0) → Int := fun j => if j.val = 0 then r else n
    have pair (j : Fin (arity 0)) :
        j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ := by
      have : j.val < 2 := j.isLt
      simp [Fin.ext_iff]
      omega
    refine .guards a b ?_ ?_ (fun le => (exclude
      ⟨le ⟨0,by decide⟩,le ⟨1,by decide⟩⟩).elim)
    · intro j
      rcases pair j with eq | eq <;> subst j
      · exact .lit 1
      · exact .var rfl
    · intro j
      rcases pair j with eq | eq <;> subst j <;> exact .var rfl
  · exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun _ => d.pack_ok post)

theorem definition (base : d.post n k d.base)
    (step : Judgment inv mode true (d.scopedEnv Γ n) d.step (d.result n k)) :
    Judgment inv mode true (Γ.push 0 d.scheme) d.rhs (d.arrow n k) := by
  apply Judgment.abs
  intro i
  refine .arm (.inr (.bind ..)) ?_
  intro Δ bind _
  cases bind
  refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun _ => .abs ?_)
  intro j
  have cases : j = 0 ∨ j = 1 := by omega
  rcases cases with eq | eq <;> subst j
  · refine .arm (.inr (.ctor (k := zero) () (fun _ _ j => Fin.elim0 j))) ?_
    intro Δ bind _
    obtain rfl := zp_iff.mp bind
    exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun _ => d.pack_ok base)
  · refine .arm (.inr (.ctor (k := succ) () (fun _ _ _ => .bind ..))) ?_
    intro Δ bind _
    obtain rfl := sp_iff.mp bind
    exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun _ => step)

theorem run {a : Expr} (proof : ∀ n k, d.domain n k →
    Judgment inv mode true (Γ.push 0 d.scheme) d.rhs (d.arrow n k)) (ok : d.domain n k)
    (arg : Judgment inv mode false (Γ.push 0 d.scheme) a depth) :
    Judgment inv mode c Γ (d.program n a) (d.result n k) := by
  refine .letRec (by trivial) ?_ ⟨_,n,k,ok,rfl⟩
    (.app (.app (.var ⟨n,k,ok,rfl⟩) (.lit n)) arg)
  rintro _ ⟨m,j,pre,rfl⟩
  exact proof _ _ pre

end InvarGenT.Runtime.Shared.Run
