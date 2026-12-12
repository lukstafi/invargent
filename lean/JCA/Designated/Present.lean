import JCA.Designated.Projection
import JCA.Maximal.Words

namespace JCA.Designated
open Pattern Certificate

variable {S H I : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n)

def atom (i : Fin n) (t : Pattern rank (Var n H)) : Eqn rank (Var n H) :=
  ⟨hole (.inl i),t⟩

theorem solved_equations {xs : List (Fin n)} (nd : xs.Nodup)
    {p : Fin n → Pattern rank (Var n H)}
    (independent : ∀ i ∈ xs, ∀ j ∈ xs, ¬ occurs (.inl j) (p i)) : Solved (equations xs p) := by
  constructor
  · rw [equations,List.map_map]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro i j ne eq
    exact ne (Sum.inl.inj (Option.some.inj eq))
  · intro e mem
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp mem
    refine ⟨rfl,?_⟩
    intro x h hit
    obtain ⟨f,mf,ef⟩ := List.mem_map.mp hit
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mf
    cases Option.some.inj ef
    exact independent i m j mj ((mem_vars ..).mp h)

variable (P : Fin n → Pattern rank H)

theorem no_public (i j) : ¬ occurs (.inl j) (solved P (.inl i)) := by
  rw [solved,occurs_sub]
  rintro ⟨_,_,h⟩
  cases (show Sum.inl j = _ from h)

theorem present_solved : Solved (present P) :=
  solved_equations (Maximal.Samples.names_nodup n) (fun i _ j _ => no_public P i j)

theorem sole {e} (m : e ∈ present P) {i} (h : Uses e i) : head? e = some (.inl i) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  rcases (uses_iff ..).mp h with l | r
  · cases Sum.inl.inj l
    rfl
  · exact (no_public P j i r).elim

theorem present_escape (diag : ∀ i, U i → K i → order i i) (mode : Rule) :
    Escape U K order mode (present P) := by
  have localOrder (e) (m : e ∈ present P) (u k) (hu : U u) (hk : K k)
      (occ : Uses e u) (head : head? e = some (.inl k)) : order u k := by
    cases Sum.inl.inj (Option.some.inj ((sole P m occ).symm.trans head))
    exact diag u hu hk
  apply both_suffice
  · intro e m
    left
    rintro ⟨k,hk,hit⟩ u hu occ
    exact ⟨k,hk,hit,localOrder _ m u k hu hk occ (sole P m hit)⟩
  · exact ⟨present_solved P,fun e m k hk head u hu occ => localOrder e m u k hu hk occ head⟩

variable (T : Mask n) (mode : Rule) (D C : I → Constraint rank (Fin n))

theorem tail_patterns (A : Alphabet rank) (diag : ∀ i, U i → K i → order i i) :
    HasTail U K order T mode D C ↔
    ∃ (X : Type) (Q : Fin n → Pattern rank X), Fresh U T Q ∧ Answers D C (inst Q) := by
  constructor
  · rintro ⟨_,E,_,t,h⟩
    obtain ⟨_,_,win⟩ := (trailing_iff U T E A.base).mp t
    obtain ⟨Q,p⟩ := presents_of_sat (win (fun _ => A.base))
    refine ⟨_,Q,(projection_iff U T Q A p.eq).mp t,?_⟩
    rwa [← p.eq]
  · rintro ⟨X,Q,scope,h⟩
    exact ⟨X,present Q,present_escape U K order Q diag mode,(present_iff U T Q A).mpr scope,
      by rw [projects_present]; exact h⟩

end JCA.Designated
