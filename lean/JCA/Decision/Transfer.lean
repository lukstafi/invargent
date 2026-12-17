import JCA.Branching.Frames
import JCA.Certificate.Necessary
import JCA.Certificate.Pack
import JCA.Decision.Hardness

namespace JCA.Decision.Hardness
open Certificate Pattern

variable {S X Y : Type} {rank : S → Nat} {q n : Nat}
    (b : Branch rank) (z : Zero rank) (rank₀ : Fin q → Nat)

private def tag : Nat → Term rank n
  | 0 => z.term
  | i+1 => b.pair (tag i) z.term

/-- Every frame has a closed tag and one list entry for each argument. -/
def encoding : Branching.Frames rank₀ rank where
  frame i := b.pair (tag b z i.val) (b.pack z hole (List.finRange (rank₀ i)))

private theorem tag_depth (θ : Inputs rank n) (i : Nat) :
    ((tag b z i).eval θ).depth = i + 1 := by
  induction i with
  | zero =>
    apply Nat.le_antisymm (z.depth θ)
    rw [Zero.term, eval, Tree.depth]
    omega
  | succ i ih =>
    rw [tag, Branch.pair, eval]
    apply Nat.le_antisymm
    · apply Tree.depth_le
      intro j
      split
      · exact Nat.le_of_eq ih
      · exact Nat.le_trans (z.depth θ) (by omega)
    · have h := b.enough
      refine Nat.lt_of_le_of_lt ?_ (Tree.shallower _ ⟨0,by omega⟩)
      exact Nat.le_of_eq ih.symm

/-- Re-evaluate both packs at the same valuation so that recovery
    compares the lifted entries coordinate by coordinate. -/
private theorem pack_injective (u v : Inputs rank n)
    (h : (b.pack z hole (List.finRange n)).eval u =
      (b.pack z hole (List.finRange n)).eval v) : u = v := by
  have lifted (w : Inputs rank n) :
      (b.pack z (fun i => lift (w i)) (List.finRange n)).eval u =
        (b.pack z hole (List.finRange n)).eval w := by
    have e := b.sub_pack z hole (List.finRange n) (fun i => lift (w i))
    simp only [sub] at e
    rw [← e, eval_sub]
    simp
  rw [← lifted u, ← lifted v] at h
  funext i
  simpa using b.recover z h i (List.mem_ofFn.mpr ⟨i,rfl⟩)

private abbrev Layer (r : S → Nat) (r₀ : Fin q → Nat) :=
  (i : Fin q) × Inputs r (r₀ i)

private def wrap (p : Layer rank rank₀) : Tree rank :=
  ((encoding b z rank₀).frame p.1).eval p.2

private theorem unique_layer (p p' : Layer rank rank₀)
    (h : wrap b z rank₀ p = wrap b z rank₀ p') : p = p' := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,v⟩ := p'
  simp only [wrap, encoding, Branch.pair, eval] at h
  have same := eq_of_heq (Tree.node.inj h).2
  have le := b.enough
  have head : (tag b z i.val).eval u = (tag b z j.val).eval v :=
    congrFun same ⟨0,by omega⟩
  have eq : i = j := Fin.ext (Nat.succ.inj
    ((tag_depth b z u i.val).symm.trans ((congrArg Tree.depth head).trans (tag_depth b z v j.val))))
  subst j
  rw [pack_injective b z u v (congrFun same ⟨1,le⟩)]

private theorem smaller (p : Layer rank rank₀) (i : Fin (rank₀ p.1)) :
    (p.2 i).nodes < (wrap b z rank₀ p).nodes := by
  have occ (xs : List (Fin (rank₀ p.1))) (mem : i ∈ xs) :
      occurs i (b.pack z hole xs) := by
    induction xs with
    | nil => contradiction
    | cons j xs ih =>
      have le := b.enough
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨⟨0,by omega⟩,rfl⟩
      · exact ⟨⟨1,le⟩,ih m⟩
  unfold wrap
  simp only [encoding, Branch.pair, eval]
  refine Nat.lt_of_le_of_lt ?_ (Tree.smaller _ ⟨1,b.enough⟩)
  exact occurs_size (occ (List.finRange _) (List.mem_ofFn.mpr ⟨i,rfl⟩)) p.2

/-- Match just the outer frame. Substituted arguments may contain any
    target symbols, including symbols outside the encoding. -/
noncomputable def decode (t : Tree rank) : Pattern rank₀ Unit := by
  classical
  exact if h : ∃ p, wrap b z rank₀ p = t then
    node h.choose.1 (fun i => decode (h.choose.2 i))
  else hole ()
termination_by t.nodes
decreasing_by
  exact Nat.lt_of_lt_of_le (smaller b z rank₀ h.choose i)
    (Nat.le_of_eq (congrArg Tree.nodes h.choose_spec))

private theorem decode_wrap (p : Layer rank rank₀) :
    decode b z rank₀ (wrap b z rank₀ p) =
      node p.1 (fun i => decode b z rank₀ (p.2 i)) := by
  have h : ∃ a, wrap b z rank₀ a = wrap b z rank₀ p := ⟨p,rfl⟩
  rw [decode, dif_pos h, unique_layer b z rank₀ _ p h.choose_spec]

private theorem decode_other (t : Tree rank) (h : ∀ p, wrap b z rank₀ p ≠ t) :
    decode b z rank₀ t = hole () := by
  rw [decode, dif_neg (fun ⟨p,hp⟩ => h p hp)]

theorem decode_encode (u : Pattern rank₀ X) (θ : X → Tree rank) :
    decode b z rank₀ (((encoding b z rank₀).term u).eval θ) =
      u.sub (decode b z rank₀ ∘ θ) := by
  induction u with
  | hole => rfl
  | node i args ih =>
    rw [Branching.Frames.term, eval_sub, sub]
    exact (decode_wrap b z rank₀ ⟨i,fun j => ((encoding b z rank₀).term (args j)).eval θ⟩).trans
      (congrArg (node i) (funext ih))

variable {rank₀} {E : Constraint rank₀ X}

theorem preserves {σ : X → Pattern rank₀ Y} (h : Unifies E σ) :
    Unifies ((encoding b z rank₀).translate E) ((encoding b z rank₀).term ∘ σ) := by
  intro e mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  simp only [Branching.Frames.eqn, Function.comp_def, Branching.Frames.sub_term, h e he]

theorem reflects {θ : X → Tree rank} (h : Holds ((encoding b z rank₀).translate E) θ) :
    Unifies E (decode b z rank₀ ∘ θ) := by
  intro e he
  rw [← decode_encode, ← decode_encode]
  exact congrArg _ (h _ (List.mem_map.mpr ⟨e,he,rfl⟩))

theorem unifiable_iff (E : Constraint rank₀ X) :
    (∃ θ, Holds ((encoding b z rank₀).translate E) θ) ↔
      ∃ (Y : Type) (σ : X → Pattern rank₀ Y), Unifies E σ := by
  constructor
  · rintro ⟨θ,h⟩
    exact ⟨Unit,_,reflects b z h⟩
  · rintro ⟨Y,σ,h⟩
    exact ⟨_,(preserves b z h).instances (fun _ => z.tree)⟩

/-- The finite source of the three-block reduction needs no constant. -/
theorem transfer_iff {k : Nat} (E : Constraint rank₀ (Fin k)) :
    HasPrefixAnswer (prefixOne (k := k)) (fun _ : Unit => [])
        (fun _ => shiftC ((encoding b z rank₀).translate E)) ↔
      ∃ (Y : Type) (σ : Fin k → Pattern rank₀ Y), Unifies E σ := by
  have diff : z.letter ≠ b.letter := by
    intro eq
    have hz := z.nullary
    rw [eq] at hz
    have := b.enough
    omega
  exact (true_premise_iff ⟨z.tree,z.letter,b.letter,diff⟩ _).trans (unifiable_iff b z E)

end JCA.Decision.Hardness
