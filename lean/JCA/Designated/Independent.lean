import JCA.Designated.Last
import JCA.Designated.Substitution

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U K T : Mask n} {order : Comparison n} {pub : Comparison n}
  {priv : Mask n} {E C : System rank n} {u : Fin n} [DecidablePred T]

theorem vary (A : Alphabet rank) (last : Last U u) (keep : ¬ T u)
    (ok : Leading U T (reads pub priv) (embed E)) :
    ∃ t, Holds E t ∧ ∀ a, ∃ s, Holds E s ∧ s u = a ∧
      ∀ j, ¬ T j → j ≠ u → t j = s j := by
  obtain ⟨σ,allowed,_,_,w⟩ := (by_substitution U T pub priv E).mp ok
  rename_i play legal
  let base := fun _ : Fin n => A.base
  let row := fun v i => (σ i).eval (play v)
  have hit (v) : Holds E (row v) := (holds_map ..).mp (w v)
  refine ⟨row base,hit _,?_⟩
  intro a
  let arg := setAt base u a
  have value : row arg u = a := by
    simp [row,allowed.1 _ keep,eval,legal.1 _ last.1,arg,setAt]
  refine ⟨_,hit arg,value,?_⟩
  intro i hi ne
  have same (j) (diff : j ≠ u) : base j = arg j := (if_neg diff).symm
  simp only [row,allowed.1 _ hi,eval]
  by_cases src : U i
  · rw [legal.1 i src,legal.1 i src]
    exact same _ ne
  · exact legal.2 i src _ _ (fun j _ lt => same j (fun e => last.2 i src (e ▸ lt)))

/-- For a leading answer, freeze the original public moves except for
    the last universal. The mixed row can also freeze all substituted
    coordinates. This argument works at every constructor arity. -/
theorem independent (A : Alphabet rank) (last : Last U u) (keep : ¬ T u)
    (tested : ∀ i, T i → K i) (late : ∀ k, K k → ¬ order u k)
    (esc : Weak U K order (embed E))
    (ok : Leading U T (reads pub priv) (embed E)) :
    ∃ t, ∀ a, Holds E (setAt t u a) := by
  obtain ⟨t,left,rows⟩ := vary A last keep ok
  refine ⟨t,?_⟩
  intro a
  obtain ⟨s,right,eq,same⟩ := rows a
  rw [← eq]
  exact mix A last tested late esc left right same

variable {mode : Rule}

theorem weak_independent (A : Alphabet rank) (last : Last U u) (keep : ¬ T u)
    (tested : ∀ i, T i → K i) (late : ∀ k, K k → ¬ order u k)
    (weak : mode ≠ .strong)
    (yes : HasLead U K order T mode (fun _ : Unit => []) (fun _ => C) pub priv) :
    ∃ t, ∀ a, Holds C (setAt t u a) := by
  obtain ⟨F,_,ok⟩ := core.mp yes
  obtain ⟨esc,v,_,r⟩ := single_iff.mp ok
  have h : Weak U K order (embed F) := by
    cases mode with
    | weak => exact esc
    | both => exact esc.1
    | strong => exact (weak rfl).elim
  obtain ⟨t,w⟩ := independent A last keep tested late h v
  exact ⟨t,fun a => r _ (w a) (by simp [Holds])⟩

end JCA.Designated
