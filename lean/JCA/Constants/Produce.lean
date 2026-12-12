import JCA.Constants.Encode
import JCA.Constants.Solutions

namespace JCA.Constants.Verifier
open DAG Pattern

variable {q n t : Nat} {rank : Fin q → Nat} (only : ∀ s, rank s = 0)

def gate : Pattern rank (Fin n) → Gate rank (Fin n) (Fin n)
  | .hole i => .input i
  | .node a _ => .node a (fun i => False.elim (by have := only a; have := i.isLt; omega))

def plan (P : Candidate rank n) : Plan rank n n :=
  ⟨tableOf (fun i => gate only (P i)),Vector.ofFn id⟩

theorem realizes (P : Candidate rank n) : (plan only P).Realizes P := by
  refine ⟨P,?_,fun i => by simp [plan,get_ofFn]⟩
  intro i
  simp only [plan,read_tableOf]
  cases P i with
  | hole => rfl
  | node a args => simp [gate,Gate.term,leaf_eq only]

def payload (P : Candidate rank n) : Bits :=
  (witness rank n).pack (promote P,⟨⟨n,Nat.lt_succ_self _⟩,plan only P⟩)

theorem payload_size (P : Candidate rank n) : (payload only P).length ≤ bits q n :=
  witness_size only _

variable (U : Fin n → Prop) [DecidablePred U] (D C : Fin t → Constraint rank (Fin n))

/-- The generated certificate records one gate per coordinate. The
    scope test in the graph verifier checks canonicity independently. -/
theorem payload_iff (A : Alphabet rank) (P : Candidate rank n) :
    (execute only (sourceOf only U D C) (payload only P)).1 ↔
      Canonical U P ∧ Answers D C (inst P) := by
  rw [((polynomial_verifier only A _).1 _).1,sourceOf,machine_pack only]
  let W : Witness rank n := (promote P,⟨⟨n,Nat.lt_succ_self _⟩,plan only P⟩)
  change bitCheck (mask U) (family only D C) ((witness rank n).pack W) ↔ _
  rw [bitCheck,((witness rank n).exactly_iff _ W).mpr rfl]
  change verify (mask U) (promote P) (family only D C) (plan only P) ↔ _
  rw [verify_iff A _ _ (represents ..) (realizes only P)]
  simp only [checks_iff A,Answers]
  constructor
  · rintro ⟨ext,scope,good⟩
    have sub := extends_iff.mp ext
    rw [universal_mask] at sub
    refine ⟨⟨fun i u => (promoted _).mp (sub i u),?_⟩,good⟩
    intro i j eq
    by_cases root : universal (promote P) i
    · have same := hole.inj (eq.symm.trans ((promoted _).mp root))
      subst j
      exact ⟨Fin.le_refl _,eq⟩
    · obtain ⟨hj,lt⟩ := scope.2 i root j (by rw [eq]; exact rfl)
      exact ⟨Fin.le_of_lt lt,(promoted _).mp hj⟩
  · rintro ⟨can,good⟩
    have h : Canonical (universal (mask U)) P := by rwa [universal_mask]
    obtain ⟨e,s⟩ := as_strategy only h
    exact ⟨e,s,good⟩

def produce (letters : List (Fin q)) :=
  (search only letters U (Family.rows t) D C).map (payload only)

theorem produce_iff (A : Alphabet rank) (letters : List (Fin q)) (full : ∀ s, s ∈ letters) :
    (produce only U D C letters).isSome ↔ HasPrefixAnswer U D C := by
  rw [produce,Option.isSome_map']
  exact search_iff only letters U _ D C full (Space.fin t).complete A

theorem produce_sound (A : Alphabet rank) (letters : List (Fin q)) (full : ∀ s, s ∈ letters)
    {w : Bits} (yes : produce only U D C letters = some w) :
    w.length ≤ bits q n ∧ (execute only (sourceOf only U D C) w).1 := by
  obtain ⟨P,h,rfl⟩ := Option.map_eq_some'.mp yes
  exact ⟨payload_size only P,(payload_iff only U D C A P).mpr
    (search_sound only letters U _ D C full (Space.fin t).complete A h)⟩

end JCA.Constants.Verifier
