import JCA.Colouring.PinsForward
import JCA.Colouring.Readers

namespace JCA.Colouring.Pins.Untagged
open Pattern
variable {S : Type} {rank : S → Nat} {n m : Nat}
variable (K : Kit rank) (G : Graph n m)

/-- Remove the tag from the palette and from the required endpoint pairs.
    The premise and all variable positions are unchanged. -/
def palette := K.seq ((indices 6).map K.raw)
def page (m : Nat) := K.seq ((indices m).map fun _ => palette K)
def C : Constraint rank (Idx n m) :=
  ⟨hole (y n m),lift (page K m)⟩ ::
    (indices m).map fun e =>
      ⟨hole (h n e), K.pair (hole (x m (G.src e))) (hole (x m (G.dst e)))⟩

def Answer := One (U n m) (D rank n m) (C K G)

/-- The first allowed arc is 0 → 1. Its second child c₁ = f(a,a)
    also encodes the forbidden arc 0 → 0 in the untagged version. -/
def entry (n : Nat) (e : Fin m) (j : Fin 6) : Pattern rank (Idx n m) :=
  if j = 0 then K.pair (lift K.atom) (hole (h n e)) else lift (K.raw j)

def body (n m : Nat) : Pattern rank (Idx n m) :=
  K.pack ((indices m).map fun e => K.pack ((indices 6).map (entry K n e)))

theorem marked (θ : Env rank n m) :
    (body K n m).eval θ = page K m ↔ ∀ e, θ (h n e) = K.two := by
  simp only [body,page,palette,K.eval_pack,List.map_map,Function.comp_def]
  constructor
  · intro eq e
    have row := K.map_inj eq e (mem_indices e)
    have cell := K.map_inj row 0 (mem_indices _)
    rw [entry,if_pos rfl,K.eval_pair,eval_lift,eval] at cell
    exact (K.inj (show K.fork K.atom (θ (h n e)) = K.fork K.atom K.two from cell)).2
  · intro values
    congr 1
    apply List.map_congr_left
    intro e _
    congr 1
    apply List.map_congr_left
    intro j _
    unfold entry
    split
    · rename_i eq
      subst j
      rw [K.eval_pair,eval_lift,eval,values]
      rfl
    · exact eval_lift _ _

theorem body_scope {i : Idx n m} (occ : occurs i (body K n m)) : U n m i := by
  obtain ⟨p,mem,hp⟩ := (K.occurs_pack _ _).mp occ
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨q,mq,hq⟩ := (K.occurs_pack _ _).mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mq
  unfold entry at hq
  split at hq
  · simp only [K.occurs_pair,no_lift,occurs,false_or] at hq
    subst i
    exact e.isLt
  · exact (no_lift _ _ hq).elim

def strategy (n m : Nat) : Terms rank n m :=
  fun i =>
    if i.val < m then hole i
    else if i.val = m then body K n m
    else if i.val = m+1 then lift (page K m)
    else lift K.atom

theorem scope (n m : Nat) : Strategy (U n m) (strategy K n m) := by
  constructor
  · intro i hi; exact if_pos hi
  · intro j out i occ
    have ge : ¬j.val < m := out
    rw [strategy,if_neg ge] at occ
    split at occ
    · have lt := body_scope K occ
      refine ⟨lt,?_⟩
      unfold U at lt; omega
    · split at occ <;> exact (no_lift _ _ occ).elim

theorem pre_iff (θ : Env rank n m) : Holds (D rank n m) (read (strategy K n m) θ) ↔
    ∀ e, θ (h n e) = K.two := by
  rw [pre]
  simp only [read]
  have a : strategy K n m (y n m) = body K n m := by simp [strategy,y]
  have b : strategy K n m (z n m) = lift (page K m) := by
    simp [strategy,z, show ¬ m+1 < m by omega]
  rw [a,b,eval_lift,marked]

theorem constant (v : Fin n) : strategy K n m (x m v) = lift K.atom := by
  have ge : ¬ (x m v).val < m := by simp [x]; omega
  have ne : (x m v).val ≠ m := by simp [x]; omega
  have nz : (x m v).val ≠ m+1 := by simp [x]; omega
  rw [strategy,if_neg ge,if_neg ne,if_neg nz]

/-- Even loops pass. Every vertex returns a, and every active edge
    input is f(a,a), obtained from inside a colour. -/
theorem universal : Answer K G := by
  refine (one_iff K.alphabet _ _ _).mpr ⟨_,scope K n m,
    ⟨fun _ => K.two,(pre_iff K _).mpr fun _ => rfl⟩,?_⟩
  intro θ active
  have values := (pre_iff K _).mp active
  simp only [Holds,C,List.forall_mem_cons,List.forall_mem_map,eval_lift,eval,K.eval_pair]
  constructor
  · have a : strategy K n m (y n m) = body K n m := by simp [strategy,y]
    rw [read,a]
    exact (marked K _).mpr values
  · intro e _
    rw [copied (scope K n m),values]
    simp only [read,constant,eval_lift]
    rfl

end JCA.Colouring.Pins.Untagged
