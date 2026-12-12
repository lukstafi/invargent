import InvarGenT.Native.DotprodPath

namespace InvarGenT.Native.Dotprod.Machine
open Arrays Controls Runtime Formula
variable {w n m i : Nat} {ρ : Store Addr} {a : Expr}

private theorem choose {j : Fin 2} (fn : ρ 5 = .fn)
    (arg : Executes w n m ρ a (.num i)) (ok : Guard w n m i j)
    (ret : Executes w n m (frame n i) (body j) (.num 0)) :
    Executes w n m ρ (.app (.var 5) a) (.num 0) := by
  obtain ⟨u,v,l,r,el,er,hl,hr,le⟩ := ok
  exact .apply (p := pat) (m := count) (l := left) (r := right) (e := body)
    (saved := saved n) (u := fun _ => u) (w := fun _ => v)
    (a₁ := fun _ => l) (a₂ := fun _ => r)
    j (.var 5) arg (by rw [fn]; rfl) (.bind 0 (Addr.num i))
    (fun _ => el) (fun _ => er) (fun _ => ⟨hl,hr,le⟩) ret

private theorem finishes (rep : Fits w n) (order : n ≤ m) (fn : ρ 5 = .fn)
    (arg : Executes w n m ρ a (.num i)) (le : i ≤ n) (fuel : Nat) (bound : n-i ≤ fuel) :
    Executes w n m ρ (.app (.var 5) a) (.num 0) := by
  induction fuel generalizing ρ a i with
  | zero =>
    have eq : i = n := by omega
    subst i
    exact choose fn arg (done_guard rep) (.lit (stored (exact_nat rep (Nat.zero_le _))))
  | succ fuel ih =>
    by_cases eq : i = n
    · subst i
      exact choose fn arg (done_guard rep) (.lit (stored (exact_nat rep (Nat.zero_le _))))
    · have h : i < n := by omega
      have cont : Executes w n m (frame n i) next (.num 0) :=
        ih rfl (increment rep h) (by omega) (by omega)
      exact choose fn arg (continue_guard rep h)
        (.letIn (left_read rep h) (.wild _)
          (.letIn (right_read rep h (by omega)) (.wild _) cont))

theorem returns (rep : Fits w n) (order : n ≤ m) (σ : Scheme) :
    Executes w n m entry (program σ) (.num 0) := by
  have firstArg : Executes w n m (saved n) (.lit 0) (.num 0) :=
    .lit (stored (exact_nat rep (Nat.zero_le _)))
  exact .letIn (array_length rep) (.bind 6 (Addr.num n))
    (.letRec (u := Addr.fn) (.closure rfl)
      (finishes rep order rfl firstArg (Nat.zero_le _) n (by omega)))

/-- For this access loop, inference has the same exact cutoff as native
    safety, and in the safe case there is an actual finite return. -/
theorem classification (rep : Fits w n) (A : Ty) :
    (∃ σ t, Accepted Valid (gen plain true (base A n m)
      ((Config.mk w true).shadow (program σ)) t)) ↔
      Safe w n m (progress n) ∧ Executes w n m entry (run n) (.num 0) := by
  rw [inference_iff rep,safe_iff rep]
  exact ⟨fun order => ⟨order,returns rep order _⟩, And.left⟩

end InvarGenT.Native.Dotprod.Machine
