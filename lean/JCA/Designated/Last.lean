import JCA.Designated.Core

namespace JCA.Designated
open Pattern Certificate

variable {S X : Type} {rank : S → Nat} {n : Nat}

/-- An unobserved source can vary independently at every ordinary
    solution, even when the source occurs in the syntax of an atom. -/
theorem unobserved (A : Alphabet rank) {I : Information X} {E : Constraint rank X}
    (win : I.Wins E) {x} (src : I.source x)
    (hidden : ∀ j, ¬ I.source j → ¬ I.sees j x)
    {t s} (h : Holds E t) (agree : ∀ j, j ≠ x → t j = s j) : Holds E s := by
  classical
  obtain ⟨μ,mgu⟩ := mgu_of_holds h
  have scope := Information.necessary A mgu win
  obtain ⟨p,eq,uniq,seen⟩ := scope x src
  let ρ := fun y => if y = p then s x else t y
  refine (mgu.instances s).mpr ⟨ρ,?_⟩
  intro j
  by_cases same : j = x
  · subst j
    simp [eq,eval,ρ]
  · have misses : ¬ occurs p (μ j) := by
      intro occ
      by_cases input : I.source j
      · obtain ⟨q,e,_⟩ := scope j input
        rw [e] at occ
        exact same (uniq j input (e.trans (congrArg hole (Eq.symm occ)))).symm
      · exact hidden j input (seen j input occ)
    rw [← agree j same,← show (μ j).eval t = t j from congrFun (mgu.ground h) j]
    exact congr_eval _ fun y occ => (if_neg (fun e : y = p => misses (e ▸ occ))).symm

variable {U K T : Mask n} {order : Comparison n} {pub : Comparison n}
  {priv : Mask n} {E : System rank n} {u : Fin n}

def Last (U : Mask n) (u : Fin n) := U u ∧ ∀ j, ¬ U j → ¬ u < j

def setAt (t : Inputs rank n) (i : Fin n) (a : Tree rank) :=
  fun j => if j = i then a else t j

theorem embed_uses (e : Eqn rank (Fin n)) (i) :
    Uses (embedEq e) i ↔ occurs i e.lhs ∨ occurs i e.rhs := by
  rw [uses_iff]
  exact or_congr (embed_occ ..) (embed_occ ..)

/-- A scoped atom mentioning the last universal cannot mention any
    substituted coordinate if none of its designated partners is legal.
    An individually valid atom is insensitive to the last universal. -/
theorem mix (A : Alphabet rank) (last : Last U u)
    (tested : ∀ i, T i → K i) (late : ∀ k, K k → ¬ order u k)
    (esc : Weak U K order (embed E))
    {t s} (left : Holds E t) (right : Holds E s)
    (same : ∀ j, ¬ T j → j ≠ u → t j = s j) : Holds E (setAt t u (s u)) := by
  intro e m
  have away (j) (ne : j ≠ u) : t j = setAt t u (s u) j := (if_neg ne).symm
  rcases esc _ (List.mem_map.mpr ⟨e,m,rfl⟩) with scope | v
  · by_cases used : Uses (embedEq e) u
    · have localEq (j) (hit : Uses (embedEq e) j) : s j = setAt t u (s u) j := by
        by_cases atU : j = u
        · subst j; exact (if_pos rfl).symm
        have keep : ¬ T j := by
          intro t
          obtain ⟨k,hk,_,ord⟩ := scope ⟨j,tested j t,hit⟩ u last.1 used
          exact late k hk ord
        exact (same j keep atU).symm.trans (away j atU)
      rw [← congr_eval (θ := s) e.lhs (fun j h => localEq j ((embed_uses ..).mpr (.inl h))),
        ← congr_eval (θ := s) e.rhs (fun j h => localEq j ((embed_uses ..).mpr (.inr h)))]
      exact right e m
    · have avoid (j) (o : occurs j e.lhs ∨ occurs j e.rhs) : j ≠ u :=
        fun eq => used ((embed_uses ..).mpr (eq ▸ o))
      rw [← congr_eval (θ := t) e.lhs (fun j h => away j (avoid j (.inl h))),
        ← congr_eval (θ := t) e.rhs (fun j h => away j (avoid j (.inr h)))]
      exact left e m
  · have one : Holds [e] t := fun i hit => List.mem_singleton.mp hit ▸ left e m
    exact unobserved A ((original_iff U [e]).mp v) last.1 last.2 one away e (.head _)

end JCA.Designated
