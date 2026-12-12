import JCA.Designated.Promoted

namespace JCA.Designated.Ports
open Pattern Certificate

variable {X S : Type} {rank : S → Nat} {n : Nat}

/-- Change any collection of source coordinates unseen by computed
    moves. Distinct source residuals can be assigned in parallel. -/
theorem hidden (A : Alphabet rank) {I : Information X} {E : Constraint rank X}
    (win : I.Wins E) {H : X → Prop}
    (free : ∀ x, H x → I.source x ∧ ∀ j, ¬ I.source j → ¬ I.sees j x)
    {t s} (h : Holds E t) (agree : ∀ j, ¬ H j → t j = s j) : Holds E s := by
  classical
  obtain ⟨μ,mgu⟩ := mgu_of_holds h
  have scope := Information.necessary A mgu win
  let ref := fun p => ∃ x, H x ∧ μ x = hole p
  let ρ := fun p => if a : ref p then s a.choose else t p
  refine (mgu.instances s).mpr ⟨ρ,?_⟩
  intro j
  by_cases change : H j
  · obtain ⟨p,e,uniq,_⟩ := scope j (free _ change).1
    have yes : ref p := ⟨j,change,e⟩
    have eq := uniq _ (free _ yes.choose_spec.1).1 yes.choose_spec.2
    simp only [e,eval,ρ,dif_pos yes,← eq]
  · rw [← agree j change,← show (μ j).eval t = t j from congrFun (mgu.ground h) j]
    apply congr_eval
    intro p occ
    apply Eq.symm
    apply dif_neg
    rintro ⟨x,hx,eq⟩
    obtain ⟨q,e,uniq,seen⟩ := scope x (free _ hx).1
    cases hole.inj (e.symm.trans eq)
    by_cases src : I.source j
    · obtain ⟨_,copy,_⟩ := scope j src
      rw [copy] at occ
      exact change ((uniq _ src (copy.trans (congrArg hole (Eq.symm occ)))) ▸ hx)
    · exact (free _ hx).2 j src (seen _ src occ)

variable {U K T : Mask n} {order : Comparison n}
    {E : System rank n}

def Hidden (U K : Mask n) (order : Comparison n) (j : Fin n) :=
  Last U j ∧ ∀ k, K k → ¬ order j k

noncomputable def varyHidden (U K : Mask n) (order : Comparison n) (t s : Inputs rank n) :
    Inputs rank n := by
  classical
  exact fun j => if Hidden U K order j then s j else t j

theorem mix (A : Alphabet rank) (esc : Weak U K order (embed E))
    {t s} (left : Holds E t) (right : Holds E s)
    (agree : ∀ j, ¬ Hidden U K order j → ¬ K j → t j = s j) :
    Holds E (varyHidden U K order t s) := by
  classical
  have same (j) (no : ¬ Hidden U K order j) : t j = varyHidden U K order t s j :=
    (if_neg no).symm
  intro e m
  rcases esc _ (List.mem_map.mpr ⟨_,m,rfl⟩) with scope | valid
  · by_cases key : ∃ k, K k ∧ Uses (embedEq e) k
    · have localEq (i) (h : Uses (embedEq e) i) : t i = varyHidden U K order t s i := by
        apply same
        intro late
        obtain ⟨k,hk,_,ok⟩ := scope key i late.1.1 h
        exact late.2 k hk ok
      rw [← congr_eval (θ := t) e.lhs (fun j h => localEq j ((embed_uses ..).mpr (.inl h))),
        ← congr_eval (θ := t) e.rhs (fun j h => localEq j ((embed_uses ..).mpr (.inr h)))]
      exact left _ m
    · have localEq (i) (h : Uses (embedEq e) i) : s i = varyHidden U K order t s i := by
        by_cases yes : Hidden U K order i
        · exact (if_pos yes).symm
        · exact (agree i yes (fun hk => key ⟨i,hk,h⟩)).symm.trans (same i yes)
      rw [← congr_eval (θ := s) e.lhs (fun j h => localEq j ((embed_uses ..).mpr (.inl h))),
        ← congr_eval (θ := s) e.rhs (fun j h => localEq j ((embed_uses ..).mpr (.inr h)))]
      exact right _ m
  · have one : Holds [e] t := fun i mi => List.mem_singleton.mp mi ▸ left e m
    exact hidden A ((original_iff U [e]).mp valid) (H := Hidden U K order)
      (fun _ h => h.1) one same e (.head _)

variable {r k : Fin n} {pub : Comparison n} {priv : Mask n} [DecidablePred T]
    {C : System rank n}

/-- When all prior parameters lie in the last universal block outside
    the key's scope, a weak answer cannot force the key to contain a
    retained input from that block. This allows arbitrarily many ports
    and substitutions that can read every public and private name. -/
theorem no_weak (A : Alphabet rank) (late : Hidden U K order r) (keep : ¬ T r)
    (key : K k) (diag : order k k)
    (ports : ∀ i, T i → ¬ K i → Hidden U K order i)
    (depends : ∀ t s, Holds C t → Holds C s → t k = s k → t r = s r) :
    ¬ HasLead U K order T .weak (fun _ : Unit => []) (fun _ => C) pub priv := by
  intro yes
  obtain ⟨_,_,h⟩ := core.mp yes
  obtain ⟨esc,win,_,rel⟩ := single_iff.mp h
  obtain ⟨t,left,rows⟩ := vary A late.1 keep win
  have fixed : ¬ Hidden U K order k := fun h => h.2 k key diag
  have all (a) : t r = a := by
    obtain ⟨s,right,eq,same⟩ := rows a
    have active := mix (K := K) (order := order) A esc left right (fun i visible public =>
      same i (fun moved => visible (ports i moved public)) (fun e => visible (e ▸ late)))
    have atK : t k = varyHidden U K order t s k := (if_neg fixed).symm
    have atR : varyHidden U K order t s r = s r := if_pos late
    exact (depends _ _ (rel _ left (by simp [Holds])) (rel _ active (by simp [Holds])) atK).trans
      (atR.trans eq)
  obtain ⟨a,b,ne⟩ := Maximal.different A
  exact ne ((all a).symm.trans (all b))

end JCA.Designated.Ports
