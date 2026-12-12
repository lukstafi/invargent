import JCA.Designated.Independent

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U K T : Mask n} {order : Comparison n} {pub : Comparison n}
  {priv : Mask n} {E C : System rank n} {u : Fin n}

def Restricted (T : Mask n) (C : System rank n) :=
  ∀ i, T i → ∃ a, ∀ t, Holds C t → t i ≠ a

theorem forced_heads (restricted : Restricted T C) (ok : Solved (embed E))
    (imp : ∀ t, Holds E t → Holds C t) :
    ∀ i, T i → some (.inl i) ∈ (embed E).map head? := by
  intro i hi
  obtain ⟨a,h⟩ := restricted i hi
  obtain ⟨s,win,free⟩ := solved_assign ok (fun _ => a)
  have yes : Holds E (fun j => s (.inl j)) := (holds_map ..).mp win
  exact Classical.byContradiction fun no => h _ (imp _ yes) (free (.inl i) no)

variable [DecidablePred T]

/-- In a solved presentation every substituted coordinate whose range
    is restricted by the conclusion needs its own definition. The strong
    test then makes each definition insensitive to the last universal. -/
theorem strong_independent (A : Alphabet rank) (last : Last U u) (keep : ¬ T u)
    (tested : ∀ i, T i → K i) (late : ∀ k, K k → ¬ order u k)
    (restricted : Restricted T C)
    (yes : HasLead U K order T .strong (fun _ : Unit => []) (fun _ => C) pub priv) :
    ∃ t, ∀ a, Holds C (setAt t u a) := by
  obtain ⟨F,_,ok⟩ := core.mp yes
  obtain ⟨esc,v,_,r⟩ := single_iff.mp ok
  have imp (t) (w : Holds F t) : Holds C t := r t w (by simp [Holds])
  have heads := forced_heads restricted esc.1 imp
  obtain ⟨t,_,rows⟩ := vary A last keep v
  rename_i sat
  refine ⟨t,?_⟩
  intro a
  obtain ⟨s,h,eq,same⟩ := rows a
  have exactRow : setAt t u a = s := by
    funext i
    rw [setAt]
    split
    · rename_i atU
      exact atU.symm ▸ eq.symm
    · rename_i ne
      by_cases hi : T i
      · obtain ⟨e,m,head⟩ := List.mem_map.mp (heads i hi)
        have l := (embed_holds F t Empty.elim).mpr sat e m
        have g := (embed_holds F s Empty.elim).mpr h e m
        rw [(head_iff ..).mp head,eval,Sum.elim_inl] at l g
        rw [l,g]
        apply congr_eval
        rintro (j|x) o
        · have notT : ¬ T j := fun hj => (esc.1.2 e m).2 _ ((mem_vars ..).mpr o) (heads j hj)
          have diff : j ≠ u := fun eq => late i (tested i hi)
            (esc.2 e m i (tested i hi) head u last.1 ((uses_iff ..).mpr (.inr (eq ▸ o))))
          exact same j notT diff
        · cases x
      · exact same i hi ne
  rw [exactRow]
  exact imp _ h

theorem all_independent (A : Alphabet rank) (last : Last U u) (keep : ¬ T u)
    (tested : ∀ i, T i → K i) (late : ∀ k, K k → ¬ order u k)
    (restricted : Restricted T C) {mode : Rule}
    (yes : HasLead U K order T mode (fun _ : Unit => []) (fun _ => C) pub priv) :
    ∃ t, ∀ a, Holds C (setAt t u a) := by
  by_cases strong : mode = .strong
  · subst mode
    exact strong_independent A last keep tested late restricted yes
  · exact weak_independent A last keep tested late strong yes

end JCA.Designated
