import JCA.LocalSlots.Rows

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

namespace Pins

variable (A : Pins r n) (m : Nat)
local notation "P" => A.program m
local notation "T" => Program.Ty P
local notation "pinG" => Frames.tree (Program.extend P) A.atom
local notation "testG" => (fun j => Frames.tree (Program.extend P) (A.target j))

theorem pinned {p : (P).Term H} {θ : H → T} (h : p.eval θ = pinG) :
    (∃ z, p = hole z) ∨ ∀ η, p.eval η = pinG := by
  cases p with
  | hole z => exact .inl ⟨z,rfl⟩
  | node s f =>
    right
    have k : (P).rank s = 0 := by rw [(Tree.node.inj h).1]; exact A.zero
    intro η
    exact Eq.trans (congr_eval _ (fun _ ⟨j,_⟩ => Fin.elim0 (Fin.cast k j))) h

theorem supplied {q : A.Answer m H} (ok : Restricted.Accept P q)
    (j : Fin n) : ∃ z i, q (.inr j) = hole z ∧ q (.inl i) = hole z := by
  classical
  obtain ⟨⟨θ,d⟩,force,⟨η,t⟩⟩ := (A.accept_iff m q).mp ok
  obtain ⟨z,e⟩ := (A.pinned m (force θ d j)).resolve_right
    (fun h => A.clash j _ (embed P ((t j).symm.trans (h η))))
  refine ⟨z,?_⟩
  by_cases donor : ∃ i, q (.inl i) = hole z
  · obtain ⟨i,h⟩ := donor
    exact ⟨i,e,h⟩
  let μ := fun u => if u = z then (P).R else θ u
  have still : A.Donors m q μ := by
    intro i
    rcases A.pinned m (d i) with ⟨u,f⟩|h
    · have ne : u ≠ z := fun eq => donor ⟨i,eq ▸ f⟩
      have orig := d i
      rw [f,eval] at orig ⊢
      exact (if_neg ne).trans orig
    · exact h μ
  have bad := force μ still j
  rw [e,eval,show μ z = (P).R from if_pos rfl] at bad
  cases (Tree.node.inj bad).1

/-- All n targets need different parameters, and each must be the
    entire scheme at a different donor. This applies to schemes over
    the full signature, including arrows, T and E. -/
theorem matching (diff : A.Distinct) {q : A.Answer m H} (ok : Restricted.Accept P q) :
    ∃ (v : Fin n → H) (f : Fin n → Fin m),
      (∀ j, q (.inr j) = hole (v j) ∧ q (.inl (f j)) = hole (v j)) ∧
      (∀ i j, v i = v j → i = j) ∧ (∀ i j, f i = f j → i = j) := by
  let v j := (A.supplied m ok j).choose
  let f j := (A.supplied m ok j).choose_spec.choose
  have pair (j) : q (.inr j) = hole (v j) ∧ q (.inl (f j)) = hole (v j) :=
    (A.supplied m ok j).choose_spec.choose_spec
  obtain ⟨η,t⟩ := ((A.accept_iff m q).mp ok).2.2
  have inj (i j) (e : v i = v j) : i = j := by
    have same : q (.inr i) = q (.inr j) := by rw [(pair i).1,(pair j).1,e]
    exact diff i j (embed P ((t i).symm.trans ((congrArg (eval η) same).trans (t j))))
  refine ⟨v,f,pair,inj,fun i j eq => inj _ _ (hole.inj (rank := (P).rank) ?_)⟩
  rw [← (pair i).2,← (pair j).2,eq]

theorem necessary (diff : A.Distinct) {q : A.Answer m H} (ok : Restricted.Accept P q) : n ≤ m := by
  obtain ⟨_,f,_,_,inj⟩ := A.matching m diff ok
  have h := Thesis.Tuples.length_bound (Constants.nodup_ofFn inj)
    (fun _ _ => (indices m).complete _)
  simpa only [indices,List.length_ofFn] using h

def scheme (h : n ≤ m) : A.Answer m (Fin m)
  | .inl i => hole i
  | .inr j => hole (Fin.castLE h j)

theorem sufficient (h : n ≤ m) : Restricted.Accept P (A.scheme m h) := by
  rw [accept_iff]
  refine ⟨⟨fun _ => pinG,fun _ => rfl⟩,fun _ d j => d (Fin.castLE h j),
    ⟨fun i => if e : i.val < n then testG ⟨_,e⟩ else pinG,?_⟩⟩
  intro j
  exact dif_pos j.isLt

theorem raw (diff : A.Distinct) (syms : Roster S) :
    HasPrefixAnswer (P).univ (P).premise (P).conclusion ↔ n ≤ m := by
  rw [Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  exact ⟨fun ⟨_,_,ok⟩ => A.necessary m diff ok, fun h => ⟨_,_,A.sufficient m h⟩⟩

end Pins
end JCA.LocalSlots
