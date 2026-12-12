import JCA.Designated.WitnessDAG

namespace JCA.Designated.DAG
open Pattern Certificate Generators

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U T : Mask n} {pub : Comparison n} {priv : Mask n} {E : System rank n}
    {G σ : Bodies rank n} (z : Zero rank) (ms : List (Term rank n))

def combined (σ G : Bodies rank n) := fun i => (σ i).sub G

structure Permission (U T : Mask n) (pub : Comparison n)
    (E : System rank n) (σ G : Bodies rank n) : Prop where
  allowed : Allowed T pub σ
  plays : (originalGame U).Strategy G
  unifies : Unifies E (combined σ G)

variable [DecidablePred T]

theorem permission_iff (A : Alphabet rank) :
    Leading U T (reads pub priv) (embed E) ↔ ∃ σ G, Permission U T pub E σ G := by
  rw [by_substitution]
  constructor
  · rintro ⟨w,a,v⟩
    obtain ⟨g,l,h⟩ := (Information.generic A).mp v
    exact ⟨w,g,a,l,(unifies_map ..).mp h⟩
  · rintro ⟨w,g,h⟩
    exact ⟨w,h.allowed,Information.realize h.plays ((unifies_map ..).mpr h.unifies)⟩

theorem compressed_permission {F : System rank n} (ok : Permission U T pub E σ G)
    (unifies : Unifies F (fun i => shrink z ms (combined σ G i))) :
    Permission U T pub F (term z ms T G σ) (inputs z ms G) := by
  refine ⟨term_allowed z ms ok.allowed,legal_moves z ms ok.plays,?_⟩
  have eq : combined (term z ms T G σ) (inputs z ms G) =
      (fun i => shrink z ms (combined σ G i)) := funext (term_eval z ms ok.allowed)
  rw [eq]
  exact unifies

def ShortPermission (U T : Mask n) (pub : Comparison n) (E : System rank n) (m : Nat) :=
  ∃ σ G, Permission U T pub E σ G ∧
    Small σ (movesBound n m) ∧ Small G (termsBound n m)

theorem small_permission {m : Nat} {F : System rank n} (ok : Permission U T pub E σ G)
    (unifies : Unifies F (fun i => shrink z ms (combined σ G i))) (le : ms.length ≤ m) :
    ShortPermission U T pub F m := by
  have bound : termsBound n ms.length ≤ termsBound n m :=
    Nat.succ_le_succ (Nat.add_le_add_right le n)
  exact ⟨_,_,compressed_permission z ms ok unifies,(term_size z ms T G σ).weaken
    (Nat.add_le_add_left (Nat.mul_le_mul_left n bound) _),(inputs_size z ms G).weaken bound⟩

/-- Arbitrary read permissions on a supplied public matrix admit
    polynomial certificates for both the terms and the game moves.
    Count only the nodes in a shared input DAG. -/
theorem witness_certificate (A : Alphabet rank) {ts} (closed : Certificate.Closed ts)
    (contains : Contains ts E) :
    Leading U T (reads pub priv) (embed E) ↔ ShortPermission U T pub E ts.length := by
  rw [permission_iff A]
  constructor
  · rintro ⟨σ,G,h⟩
    obtain ⟨z⟩ := has_zero A.base
    let V := combined σ G
    let marks := ts.map (sub V)
    have explicit (p : Term rank n) (m : p ∈ ts) :
        p.sub (fun i => shrink z marks (V i)) = shrink z marks (p.sub V) := by
      induction p with
      | hole => rfl
      | node g args ih =>
        have mark : (node g args).sub V ∈ marks := List.mem_map.mpr ⟨_,m,rfl⟩
        rw [sub] at mark
        rw [sub,sub,shrink_mark z marks mark]
        exact congrArg _ (funext fun j => ih j (closed m j))
    apply small_permission z marks h _ (Nat.le_of_eq (List.length_map _))
    intro e m
    rw [explicit _ (contains _ m).1,explicit _ (contains _ m).2]
    exact congrArg _ (h.unifies _ m)
  · exact fun ⟨σ,G,h,_⟩ => ⟨σ,G,h⟩

end JCA.Designated.DAG
