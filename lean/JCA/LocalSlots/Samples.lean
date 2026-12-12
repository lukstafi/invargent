import JCA.LocalSlots.Multiplicity

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

namespace Pins

variable (A : Pins r n) (m : Nat) (w : List (Fin n))

/-- The same target may now be requested many times, each in
    an independent slot of the declarations. -/
def select : Pins r w.length where
  pin := A.pin
  zero := A.zero
  target j := A.target (w.get j)
  clash _ := A.clash _

local notation "B" => A.select w
local notation "P" => program (A.select w) m

theorem cover (xs : List (Fin n)) (small : xs.length ≤ m) (all : ∀ i ∈ w, i ∈ xs) :
    ∃ q : (B).Answer m (Fin m), Restricted.Accept P q := by
  let k j : Fin m := ⟨xs.idxOf (w.get j),Nat.lt_of_lt_of_le
    (List.idxOf_lt_length (all _ (w.get_mem j))) small⟩
  let q : (B).Answer m (Fin m) := Sum.elim hole fun j => hole (k j)
  let η : Fin m → (P).Ty := fun i =>
    (xs[i.val]?.map fun x => (P).extend.tree (A.target x)).getD (P).R
  refine ⟨q,((B).accept_iff m q).mpr ⟨⟨fun _ => (P).extend.tree (B).atom,fun _ => rfl⟩,
    fun _ d j => d (k j),⟨η,?_⟩⟩⟩
  intro j
  change η (k j) = (P).extend.tree (A.target (w.get j))
  unfold η k
  simp only [lookup _ _ (all _ (w.get_mem j))]
  rfl

theorem needed (diff : A.Distinct) {q : (B).Answer m H} (ok : Restricted.Accept P q)
    (xs : List (Fin n)) (unique : xs.Nodup) (all : ∀ i ∈ xs, i ∈ w) :
    xs.length ≤ m := by
  have find (j : Fin xs.length) : ∃ z : Fin w.length, w.get z = xs.get j :=
    List.mem_iff_get.mp (all _ (xs.get_mem j))
  let index j := (find j).choose
  have at_index (j) : w.get (index j) = xs.get j := (find j).choose_spec
  let z j := ((B).supplied m ok (index j)).choose
  let f j := ((B).supplied m ok (index j)).choose_spec.choose
  have pair (j) : q (.inr (index j)) = hole (z j) ∧ q (.inl (f j)) = hole (z j) :=
    ((B).supplied m ok (index j)).choose_spec.choose_spec
  obtain ⟨η,test⟩ := (((B).accept_iff m q).mp ok).2.2
  have inj (i j) (e : f i = f j) : i = j := by
    have same : q (.inr (index i)) = q (.inr (index j)) := by
      rw [(pair i).1,← (pair i).2,e,(pair j).2,← (pair j).1]
    have eq := embed P ((test (index i)).symm.trans
      ((congrArg (eval η) same).trans (test (index j))))
    have found := diff (w.get (index i)) (w.get (index j)) eq
    rw [at_index,at_index,List.get_eq_getElem,List.get_eq_getElem] at found
    have ne := List.pairwise_iff_getElem.mp unique
    rcases Nat.lt_trichotomy i.val j.val with lt|he|gt
    · exact (ne _ _ i.isLt j.isLt lt found).elim
    · exact Fin.ext he
    · exact (ne _ _ j.isLt i.isLt gt found.symm).elim
  have h := Thesis.Tuples.length_bound (Constants.nodup_ofFn inj)
    (fun _ _ => (indices m).complete _)
  simpa only [indices,List.length_ofFn] using h

theorem samples_iff (diff : A.Distinct) (syms : Roster S) :
    HasPrefixAnswer (P).univ (P).premise (P).conclusion ↔ (Fixed.dedup w).length ≤ m := by
  rw [Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  constructor
  · rintro ⟨_,_,ok⟩
    exact A.needed m w diff ok _ (Fixed.dedup_unique w) (fun _ => (Fixed.dedup_mem ..).mp)
  · intro le
    obtain ⟨q,h⟩ := A.cover m w _ le (fun _ => (Fixed.dedup_mem ..).mpr)
    exact ⟨_,q,h⟩

end Pins
end JCA.LocalSlots
