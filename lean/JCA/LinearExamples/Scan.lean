import JCA.Restricted.Observe
import JCA.Certificate.Small
import JCA.Colouring.Size

namespace JCA.LinearExamples
open Pattern Restricted
variable {S B H K : Type} {rank : S → Nat}

/-- A change need only preserve a constructor at a recorded node.
    A recorded parameter may be renamed if its value stays the same. -/
structure Keeps (M : List (Pattern rank H)) (f : Pattern rank H → Pattern rank K)
    (ρ : H → Tree rank) (σ : K → Tree rank) : Prop where
  hole : ∀ x, hole x ∈ M → (f (hole x)).eval σ = ρ x
  node : ∀ {g} {args : Fin (rank g) → Pattern rank H}, node g args ∈ M →
    f (node g args) = node g (fun i => f (args i))

theorem Keeps.smaller {M N : List (Pattern rank H)} {f : Pattern rank H → Pattern rank K}
    {ρ σ} (h : Keeps M f ρ σ) (sub : ∀ p ∈ N, p ∈ M) : Keeps N f ρ σ :=
  ⟨fun x m => h.hole x (sub _ m),fun m => h.node (sub _ m)⟩

theorem total {X : Type} (l : List X) (a b : X → Nat) (le : ∀ i, a i ≤ b i) :
    (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.add_le_add (le _) ih

theorem gather {X T : Type} (l : List X) (a : X → List T) (b : X → Nat)
    (le : ∀ x, (a x).length ≤ b x) : (l.flatMap a).length ≤ (l.map b).sum := by
  simp only [List.length_flatMap]
  exact total l _ b le

def Tracked (q : Pattern rank B) (p : Pattern rank H) (ρ : H → Tree rank)
    (M : List (Pattern rank H)) :=
  ∀ {K : Type} (f : Pattern rank H → Pattern rank K) σ, Keeps M f ρ σ → Sees q ((f p).eval σ)

/-- Stop at an example blank or an answer parameter, whichever
    comes first. No path below an example blank needs to be kept. -/
theorem scan (q : Pattern rank B) (p : Pattern rank H) (ρ : H → Tree rank)
    (fits : Sees q (p.eval ρ)) :
    ∃ M, M.length ≤ Colouring.size q ∧ Tracked q p ρ M := by
  induction q generalizing p with
  | hole => exact ⟨[],Nat.zero_le _,fun _ _ _ => trivial⟩
  | node a xs ih =>
    cases p with
    | hole x =>
      refine ⟨[hole x],?_,fun f σ h => ?_⟩
      · simp [Colouring.size]
      · rw [h.hole x (.head _)]
        exact fits
    | node g args =>
      obtain ⟨ys,eq,ok⟩ := fits
      rw [eval] at eq
      obtain rfl := (Tree.node.inj eq).1
      obtain rfl := eq_of_heq (Tree.node.inj eq).2
      obtain ⟨ms,good⟩ := Classical.skolem.mp (fun i => ih i (args i) (ok i))
      let js := List.ofFn (fun i : Fin (rank g) => i)
      refine ⟨node g args :: js.flatMap ms,?_,fun f σ h => ?_⟩
      · rw [List.length_cons,Colouring.size]
        apply Nat.succ_le_succ
        have le := gather js ms (fun j => Colouring.size (xs j)) (fun j => (good j).1)
        simpa only [js,Binary.map_ofFn] using le
      · rw [h.node (.head _),eval,sees_node]
        intro i
        apply (good i).2 f σ
        exact h.smaller (fun t m => .tail _ (List.mem_flatMap.mpr
          ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩))

end JCA.LinearExamples
