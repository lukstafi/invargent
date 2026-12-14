import JCA.Colouring.PinsData
import JCA.Colouring.Controls

/- Round 27 graph and misplaced-pin controls over an arbitrary signature
   supplying a Kit: loop, repeated edge, edgeless graphs, minimal misplaced pin
   y = a, identical-body strategy control under y = z vs y = z ∧ y = G,
   single-copy palette verdict flip on the repeated edge, and edge-in-premise
   false positives. -/

namespace JCA.Colouring.PinsControls
open Pattern

variable {S : Type} {rank : S → Nat} (K : Kit rank)

/-! ### Graph fixtures: loop, repeated edge, and edgeless graphs -/

def loop : Graph 1 1 := ⟨fun _ => 0, fun _ => 0⟩

theorem loop_uncolourable : ¬ loop.Colourable := by
  rintro ⟨c, proper⟩
  exact proper 0 rfl

theorem loop_rejected : ¬ Pins.Answer K loop ∧ ¬ PinsData.Answer K loop := by
  rw [Pins.reduction, PinsData.reduction]
  exact ⟨loop_uncolourable, loop_uncolourable⟩

def repEdge : Graph 2 2 := ⟨fun _ => 0, fun _ => 1⟩

theorem repEdge_colourable : repEdge.Colourable := by
  refine ⟨fun v => if v = 0 then 0 else 1, ?_⟩
  intro e
  simp [repEdge]

theorem repEdge_accepted : Pins.Answer K repEdge ∧ PinsData.Answer K repEdge := by
  rw [Pins.reduction, PinsData.reduction]
  exact ⟨repEdge_colourable, repEdge_colourable⟩

def edgeless (n : Nat) : Graph n 0 := ⟨fun e => e.elim0, fun e => e.elim0⟩

theorem edgeless_colourable (n : Nat) : (edgeless n).Colourable :=
  ⟨fun _ => 0, fun e => e.elim0⟩

theorem edgeless_accepted (n : Nat) :
    Pins.Answer K (edgeless n) ∧ PinsData.Answer K (edgeless n) := by
  rw [Pins.reduction, PinsData.reduction]
  exact ⟨edgeless_colourable n, edgeless_colourable n⟩

/-! ### Control 1: Round 27 minimal misplaced pin (y = a) -/

def U4 (i : Fin 4) : Prop := i.val < 2

def minD (rank : S → Nat) : Constraint rank (Fin 4) :=
  [⟨hole 2, hole 3⟩]

def minC : Constraint rank (Fin 4) :=
  [⟨hole 2, lift K.atom⟩, ⟨hole 0, lift K.atom⟩, ⟨hole 1, lift K.atom⟩]

def minDMoved : Constraint rank (Fin 4) :=
  [⟨hole 2, hole 3⟩, ⟨hole 2, lift K.atom⟩]

def minCMoved : Constraint rank (Fin 4) :=
  [⟨hole 0, lift K.atom⟩, ⟨hole 1, lift K.atom⟩]

private theorem eval_atom_shape {p : Term rank 4} {θ : Val rank 4}
    (hscope : ∀ i, occurs i p → U4 i) (heq : p.eval θ = K.atom) :
    p = hole 0 ∨ p = hole 1 ∨ ∀ ρ, p.eval ρ = K.atom := by
  cases p with
  | hole i =>
    have hi : i.val < 2 := hscope i rfl
    have hcases : i = 0 ∨ i = 1 := by
      rcases i with ⟨v, hv⟩
      dsimp only at hi
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    rcases hcases with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | node g args =>
    right; right
    intro ρ
    rw [eval] at heq ⊢
    have hga : g = K.a := (Tree.node.inj heq).1
    subst hga
    rw [Kit.atom]
    congr 1
    funext i
    have := K.nullary
    have := i.isLt
    omega

/-- Round 27's minimal contrast: with y = a in the conclusion, y = z cannot
    simultaneously pin two universal inputs to a. -/
theorem minimal_conclusion_pin_rejected : ¬ One U4 (minD rank) (minC K) := by
  intro ans
  obtain ⟨B, scope, ⟨θ, active⟩, relevant⟩ := (one_iff K.alphabet _ _ _).mp ans
  have hθ : Holds (minC K) (read B θ) := relevant θ active
  have hy_eq : (B 2).eval θ = K.atom := by
    have := hθ _ (.head _)
    simpa [read, eval_lift] using this
  have hdy : (B 2).eval θ = (B 3).eval θ := by
    have := active _ (.head _)
    simpa [read] using this
  have hz_eq : (B 3).eval θ = K.atom := hdy.symm.trans hy_eq
  have sc2 : ∀ i, occurs i (B 2) → U4 i := fun i occ =>
    (scope.2 2 (by simp [U4]) i occ).1
  have sc3 : ∀ i, occurs i (B 3) → U4 i := fun i occ =>
    (scope.2 3 (by simp [U4]; omega) i occ).1
  have c2 := eval_atom_shape K sc2 hy_eq
  have c3 := eval_atom_shape K sc3 hz_eq
  have check_bad (ρ : Val rank 4) (hagree : (B 2).eval ρ = (B 3).eval ρ)
      (hbad : ρ 0 ≠ K.atom ∨ ρ 1 ≠ K.atom) : False := by
    have act : Holds (minD rank) (read B ρ) := by
      intro e mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simpa [read] using hagree
      · cases mem
    have rel := relevant ρ act
    have h0 : ρ 0 = K.atom := by
      have := rel _ (.tail _ (.head _))
      have u0 : B 0 = hole 0 := scope.1 0 (by simp [U4])
      simpa [read, u0, eval, eval_lift] using this
    have h1 : ρ 1 = K.atom := by
      have := rel _ (.tail _ (.tail _ (.head _)))
      have u1 : B 1 = hole 1 := scope.1 1 (by simp [U4])
      simpa [read, u1, eval, eval_lift] using this
    rcases hbad with hne | hne
    · exact hne h0
    · exact hne h1
  let ρ0 : Val rank 4 := fun i => if i = 0 then K.two else K.atom
  let ρ1 : Val rank 4 := fun i => if i = 1 then K.two else K.atom
  let ρboth : Val rank 4 := fun _ => K.two
  have hne : K.two ≠ K.atom := K.fork_ne _ _
  rcases c2 with h2 | h2 | h2 <;> rcases c3 with h3 | h3 | h3
  · exact check_bad ρ1 (by simp [h2, h3, eval, ρ1]) (.inr (by simp [ρ1, hne]))
  · exact check_bad ρboth (by simp [h2, h3, eval, ρboth]) (.inl (by simp [ρboth, hne]))
  · exact check_bad ρ1 (by simp [h2, eval, ρ1, h3]) (.inr (by simp [ρ1, hne]))
  · exact check_bad ρboth (by simp [h2, h3, eval, ρboth]) (.inl (by simp [ρboth, hne]))
  · exact check_bad ρ0 (by simp [h2, h3, eval, ρ0]) (.inl (by simp [ρ0, hne]))
  · exact check_bad ρ0 (by simp [h2, eval, ρ0, h3]) (.inl (by simp [ρ0, hne]))
  · exact check_bad ρ1 (by simp [h3, eval, ρ1, h2]) (.inr (by simp [ρ1, hne]))
  · exact check_bad ρ0 (by simp [h3, eval, ρ0, h2]) (.inl (by simp [ρ0, hne]))
  · exact check_bad ρ0 (by simp [h2, h3]) (.inl (by simp [ρ0, hne]))

/-- Moving y = a into the premise admits y = h, z = k. -/
theorem minimal_premise_pin_accepted : One U4 (minDMoved K) (minCMoved K) := by
  let B : Bodies rank 4 := fun i =>
    if i = 0 then hole 0
    else if i = 1 then hole 1
    else if i = 2 then hole 0
    else hole 1
  have scope : Strategy U4 B := by
    constructor
    · intro i hi
      rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by simp [U4] at hi; omega
      rcases this with rfl | rfl <;> rfl
    · intro j hj i occ
      rcases j with ⟨v, hv⟩
      have : v = 2 ∨ v = 3 := by simp [U4] at hj; omega
      rcases this with rfl | rfl
      · have : i = 0 := by simpa [B, occurs] using occ
        subst this
        exact ⟨by simp [U4], by change (0 : Nat) < 2; omega⟩
      · have : i = 1 := by simpa [B, occurs] using occ
        subst this
        exact ⟨by simp [U4], by change (1 : Nat) < 3; omega⟩
  refine (one_iff K.alphabet _ _ _).mpr ⟨B, scope, ⟨fun _ => K.atom, ?_⟩, ?_⟩
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp [read, B, eval, eval_lift]
      · cases mem
  · intro ρ act
    have h01 : ρ 0 = ρ 1 := by
      have := act _ (.head _)
      simpa [read, B, eval] using this
    have h0a : ρ 0 = K.atom := by
      have := act _ (.tail _ (.head _))
      simpa [read, B, eval, eval_lift] using this
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simpa [read, B, eval, eval_lift] using h0a
    · rcases List.mem_cons.mp mem with rfl | mem
      · simpa [read, B, eval, eval_lift] using h01.symm.trans h0a
      · cases mem

/-! ### Control 2: Identical marked bodies on a colourable nonempty graph -/

def edgeC {n m : Nat} (G : Graph n m) : Constraint rank (Pins.Idx n m) :=
  (indices m).map fun e =>
    ⟨hole (Pins.h n e), K.pair (lift K.tag)
      (K.pair (hole (Pins.x m (G.src e))) (hole (Pins.x m (G.dst e))))⟩

def pagePremiseMoved (n m : Nat) : Constraint rank (Pins.Idx n m) :=
  Pins.D rank n m ++ [⟨hole (Pins.y n m), lift (K.page m)⟩]

def dupStrategy {n m : Nat} (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) :
    Pins.Terms rank n m :=
  fun i =>
    if lt : i.val < m then hole i
    else if eq : i.val = m then Pins.body K n choice
    else if ez : i.val = m + 1 then Pins.body K n choice
    else lift (K.colour (colour ⟨i.val - (m + 2), by have := i.isLt; omega⟩))

theorem dupStrategy_scope {n m : Nat} (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) :
    Strategy (Pins.U n m) (dupStrategy K colour choice) := by
  constructor
  · intro i hi
    exact dif_pos hi
  · intro j out i occ
    have ge : ¬ j.val < m := out
    unfold dupStrategy at occ
    rw [dif_neg ge] at occ
    split at occ
    · have lt := Pins.body_scope K n choice occ
      exact ⟨lt, by unfold Pins.U at lt; omega⟩
    · split at occ
      · have lt := Pins.body_scope K n choice occ
        exact ⟨lt, by unfold Pins.U at lt; omega⟩
      · exact (no_lift _ _ occ).elim

/-- Setting both y and z to the same marked body makes y = z identically true,
    so relevance fails on any nonempty graph at h₀ = a. -/
theorem dupStrategy_fails_under_yz {n m : Nat} (G : Graph n m) (hm : 0 < m)
    (colour : Fin n → Fin 3) (choice : Fin m → Fin 6) :
    ¬ (∀ ρ, Holds (Pins.D rank n m) (read (dupStrategy K colour choice) ρ) →
      Holds (Pins.C K G) (read (dupStrategy K colour choice) ρ)) := by
  intro rel
  let ρ : Pins.Env rank n m := fun _ => K.atom
  have act : Holds (Pins.D rank n m) (read (dupStrategy K colour choice) ρ) := by
    rw [Pins.pre]
    simp [read, dupStrategy, Pins.y, Pins.z, show ¬ m + 1 < m by omega]
  have e0 := ((Pins.post K G _).mp (rel ρ act)).2 ⟨0, hm⟩
  rw [Pins.copied (dupStrategy_scope K colour choice)] at e0
  exact K.atom_ne _ _ e0

/-- Moving y = page m into the premise makes the same identical-body strategy valid. -/
theorem dupStrategy_passes_with_premise_pin {n m : Nat} (G : Graph n m)
    (colour : Fin n → Fin 3) (proper : ∀ e, colour (G.src e) ≠ colour (G.dst e)) :
    let choice := fun e => slot (colour (G.src e)) (colour (G.dst e))
    let B := dupStrategy K colour choice
    Strategy (Pins.U n m) B ∧
    (∃ θ, Holds (pagePremiseMoved K n m) (read B θ)) ∧
    (∀ ρ, Holds (pagePremiseMoved K n m) (read B ρ) → Holds (edgeC K G) (read B ρ)) := by
  intro choice B
  have hsc : Strategy (Pins.U n m) B := dupStrategy_scope K colour choice
  have haty : B (Pins.y n m) = Pins.body K n choice := by
    simp [B, dupStrategy, Pins.y]
  have hatz : B (Pins.z n m) = Pins.body K n choice := by
    simp [B, dupStrategy, Pins.z, show ¬ m + 1 < m by omega]
  have hatx (v : Fin n) : B (Pins.x m v) = lift (K.colour (colour v)) := by
    have h1 : ¬ (Pins.x m v).val < m := by simp [Pins.x]; omega
    have h2 : (Pins.x m v).val ≠ m := by simp [Pins.x]; omega
    have h3 : (Pins.x m v).val ≠ m + 1 := by simp [Pins.x]; omega
    unfold B dupStrategy
    rw [dif_neg h1, dif_neg h2, dif_neg h3]
    simp [Pins.x, Nat.add_sub_cancel_left]
  refine ⟨hsc, ?_, ?_⟩
  · let θ : Pins.Env rank n m := fun i =>
      if lt : i.val < m then K.ticket (choice ⟨i.val, lt⟩) else K.atom
    refine ⟨θ, ?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [eval, read, haty, hatz]
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp only [eval, read, haty, eval_lift]
        exact (Pins.marked K choice θ).mpr (fun e => dif_pos e.isLt)
      · cases mem
  · intro ρ act
    have hy : (Pins.body K n choice).eval ρ = K.page m := by
      have := act _ (.tail _ (.head _))
      simpa [eval, read, haty, eval_lift] using this
    have vals := (Pins.marked K choice ρ).mp hy
    intro e mem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp mem
    have hc := Pins.copied hsc ρ idx
    simp only [eval, K.eval_pair, eval_lift]
    change read B ρ (Pins.h n idx) = K.pin (read B ρ (Pins.x m (G.src idx)))
      (read B ρ (Pins.x m (G.dst idx)))
    rw [hc, vals idx]
    simp only [read, hatx, eval_lift, Kit.ticket, choice, arc_complete _ _ (proper idx)]

/-! ### Control 3: Single-copy palette verdict flip on repEdge -/

def Subtree (u : Tree rank) : Tree rank → Prop
  | .node g args => u = .node g args ∨ ∃ i, Subtree u (args i)

private theorem subtree_nodes {u t : Tree rank} (h : Subtree u t) : u.nodes ≤ t.nodes := by
  induction t with
  | node g args ih =>
    rcases h with rfl | ⟨i, hi⟩
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih i hi) (Nat.le_of_lt (Tree.smaller args i))

private theorem ticket_nodes_ge (j : Fin 6) : 1 + 5 * rank K.f ≤ (K.ticket j).nodes := by
  rw [K.ticket_size j]
  have hd : (arc j).1 ≠ (arc j).2 := arc_diff j
  have hsum : 1 ≤ (arc j).1.val + (arc j).2.val := by
    have : (arc j).1.val ≠ (arc j).2.val := fun eq => hd (Fin.ext eq)
    omega
  have := Nat.mul_le_mul_right (rank K.f) (show 5 ≤ 4 + (arc j).1.val + (arc j).2.val by omega)
  omega

private theorem raw_nodes_le (j : Fin 6) : (K.raw j).nodes ≤ 1 + 4 * rank K.f := by
  rw [K.raw_size j]
  have h1 : (arc j).1.val ≤ 2 := by omega
  have h2 : (arc j).2.val ≤ 2 := by omega
  have hd : (arc j).1 ≠ (arc j).2 := arc_diff j
  have hsum : (arc j).1.val + (arc j).2.val ≤ 3 := by
    have : (arc j).1.val ≠ (arc j).2.val := fun eq => hd (Fin.ext eq)
    omega
  have := Nat.mul_le_mul_right (rank K.f) (show 1 + (arc j).1.val + (arc j).2.val ≤ 4 by omega)
  omega

private theorem ticket_not_subtree_atom (j : Fin 6) : ¬ Subtree (K.ticket j) K.atom := by
  intro h
  have h1 := subtree_nodes h
  have h2 := ticket_nodes_ge K j
  rw [K.atom_size] at h1
  have := K.branching
  omega

private theorem ticket_not_subtree_tag (j : Fin 6) : ¬ Subtree (K.ticket j) K.tag := by
  intro h
  have h1 := subtree_nodes h
  have h2 := ticket_nodes_ge K j
  rw [K.tag_size] at h1
  have := K.branching
  omega

private theorem ticket_not_subtree_raw (j j' : Fin 6) : ¬ Subtree (K.ticket j) (K.raw j') := by
  intro h
  have h1 := subtree_nodes h
  have h2 := ticket_nodes_ge K j
  have h3 := raw_nodes_le K j'
  have := K.branching
  omega

private theorem ticket_inj {j j' : Fin 6} (h : K.ticket j = K.ticket j') : j = j' := by
  have hraw : K.raw j = K.raw j' := (K.inj h).2
  have ⟨h1, h2⟩ := K.inj hraw
  have c1 := K.different _ _ h1
  have c2 := K.different _ _ h2
  have harc : arc j = arc j' := Prod.ext c1 c2
  have hfin : ∀ a b : Fin 6, arc a = arc b → a = b := by decide
  exact hfin j j' harc

private theorem ticket_not_subtree_ticket {j j' : Fin 6} (ne : j ≠ j') :
    ¬ Subtree (K.ticket j) (K.ticket j') := by
  intro h
  unfold Kit.ticket Kit.pin Kit.fork at h
  rcases h with heq | ⟨i, hi⟩
  · exact ne (ticket_inj K heq)
  · dsimp only at hi
    split at hi
    · exact ticket_not_subtree_tag K j hi
    · split at hi
      · exact ticket_not_subtree_raw K j j' hi
      · exact ticket_not_subtree_atom K j hi

private theorem ticket_ne_seq_cons (j : Fin 6) {t : Tree rank} {ts : List (Tree rank)}
    (ht : t ≠ K.tag) : K.ticket j ≠ K.fork t (K.seq ts) :=
  fun eq => ht (K.inj eq).1.symm

private theorem ticket_not_subtree_seq (j : Fin 6) (ts : List (Tree rank))
    (hsub : ∀ t ∈ ts, ¬ Subtree (K.ticket j) t)
    (hplain : ∀ t ∈ ts, t ≠ K.tag) : ¬ Subtree (K.ticket j) (K.seq ts) := by
  induction ts with
  | nil => exact ticket_not_subtree_atom K j
  | cons t ts ih =>
    intro h
    unfold Kit.seq Kit.fork at h
    rcases h with heq | ⟨i, hi⟩
    · exact ticket_ne_seq_cons K j (hplain t (.head _)) heq
    · dsimp only at hi
      split at hi
      · exact hsub t (.head _) hi
      · split at hi
        · exact ih (fun u mu => hsub u (.tail _ mu)) (fun u mu => hplain u (.tail _ mu)) hi
        · exact ticket_not_subtree_atom K j hi

private theorem eval_unchanged_of_no_subtree {k : Nat} (u : Tree rank)
    (S_vars : Fin k → Prop) (θ ρ : Val rank k)
    (hθ : ∀ x, S_vars x → θ x = u) (hagree : ∀ x, ¬ S_vars x → ρ x = θ x)
    {p : Term rank k} (hno : ¬ Subtree u (p.eval θ)) :
    (∀ x, occurs x p → ¬ S_vars x) ∧ p.eval ρ = p.eval θ := by
  induction p with
  | hole i =>
    have hns : ¬ S_vars i := fun hs => hno (by rw [eval, hθ i hs]; cases u; exact .inl rfl)
    refine ⟨fun x occ => by cases (show x = i from occ); exact hns, ?_⟩
    simp only [eval, hagree i hns]
  | node g args ih =>
    have hchild (i : Fin (rank g)) : ¬ Subtree u ((args i).eval θ) :=
      fun hs => hno (.inr ⟨i, hs⟩)
    refine ⟨fun x occ => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := occ
      exact (ih i (hchild i)).1 x hi
    · rw [eval, eval]
      congr 1
      funext i
      exact (ih i (hchild i)).2

private theorem eval_at_unique_ticket {k : Nat} (j : Fin 6)
    (S_vars : Fin k → Prop) (θ ρ : Val rank k)
    (hθ : ∀ x, S_vars x → θ x = K.ticket j)
    (hρ : ∀ x, S_vars x → ρ x = K.atom)
    (hagree : ∀ x, ¬ S_vars x → ρ x = θ x)
    {p : Term rank k} (hval : p.eval θ = K.ticket j) :
    ((∀ x, occurs x p → ¬ S_vars x) ∧ p.eval ρ = K.ticket j) ∨
    ((∃ x, S_vars x ∧ p = hole x) ∧ p.eval ρ = K.atom) := by
  cases p with
  | hole i =>
    by_cases hs : S_vars i
    · right
      exact ⟨⟨i, hs, rfl⟩, by simp [eval, hρ i hs]⟩
    · left
      refine ⟨fun x occ => by cases (show x = i from occ); exact hs, ?_⟩
      rw [eval, hagree i hs]
      exact hval
  | node g args =>
    left
    have hchild (i : Fin (rank g)) : ¬ Subtree (K.ticket j) ((args i).eval θ) := by
      intro hsub
      have hle := subtree_nodes hsub
      have hlt : ((args i).eval θ).nodes < ((Pattern.node g args).eval θ).nodes :=
        Tree.smaller (g := g) (fun r => (args r).eval θ) i
      rw [hval] at hlt
      omega
    refine ⟨fun x occ => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := occ
      exact (eval_unchanged_of_no_subtree (K.ticket j) S_vars θ ρ hθ hagree (hchild i)).1 x hi
    · rw [← hval, eval, eval]
      congr 1
      funext i
      exact (eval_unchanged_of_no_subtree (K.ticket j) S_vars θ ρ hθ hagree (hchild i)).2

private theorem eval_seq_unique_slot {k : Nat} (j : Fin 6)
    (S_vars : Fin k → Prop) (θ ρ : Val rank k)
    (hθ : ∀ x, S_vars x → θ x = K.ticket j)
    (hρ : ∀ x, S_vars x → ρ x = K.atom)
    (hagree : ∀ x, ¬ S_vars x → ρ x = θ x)
    (pre post : List (Tree rank))
    (hpre : ∀ t ∈ pre, ¬ Subtree (K.ticket j) t ∧ t ≠ K.tag)
    (hpost : ∀ t ∈ post, ¬ Subtree (K.ticket j) t ∧ t ≠ K.tag)
    {p : Term rank k} (hval : p.eval θ = K.seq (pre ++ K.ticket j :: post)) :
    (∀ x, occurs x p → ¬ S_vars x) ∨
    ((∃ x, ∀ y, occurs y p → S_vars y → y = x) ∧
      p.eval ρ = K.seq (pre ++ K.atom :: post)) := by
  induction pre generalizing p with
  | nil =>
    simp only [List.nil_append, Kit.seq] at hval ⊢
    cases p with
    | hole i =>
      by_cases hs : S_vars i
      · exfalso
        have : K.ticket j = K.fork (K.ticket j) (K.seq post) := (hθ i hs).symm.trans hval
        exact ticket_ne_seq_cons K j (K.ticket_plain j) this
      · left
        intro x occ
        cases (show x = i from occ)
        exact hs
    | node g args =>
      rw [eval] at hval
      unfold Kit.fork at hval
      have hg : g = K.f := (Tree.node.inj hval).1
      subst hg
      have hargs := eq_of_heq (Tree.node.inj hval).2
      have h0 : (args K.fst).eval θ = K.ticket j := by
        have := congrFun hargs K.fst
        simpa [Kit.fst] using this
      have h1 : (args K.snd).eval θ = K.seq post := by
        have := congrFun hargs K.snd
        simpa [Kit.snd] using this
      have htail_no : ¬ Subtree (K.ticket j) ((args K.snd).eval θ) := by
        rw [h1]
        exact ticket_not_subtree_seq K j post (fun t mt => (hpost t mt).1) (fun t mt => (hpost t mt).2)
      have htail := eval_unchanged_of_no_subtree (K.ticket j) S_vars θ ρ hθ hagree htail_no
      have hpad (r : Fin (rank K.f)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
          (∀ x, occurs x (args r) → ¬ S_vars x) ∧ (args r).eval ρ = K.atom := by
        have hr : (args r).eval θ = K.atom := by
          have := congrFun hargs r
          simpa [hr0, hr1] using this
        have hno : ¬ Subtree (K.ticket j) ((args r).eval θ) := by
          rw [hr]; exact ticket_not_subtree_atom K j
        have hres := eval_unchanged_of_no_subtree (K.ticket j) S_vars θ ρ hθ hagree hno
        exact ⟨hres.1, hres.2.trans hr⟩
      rcases eval_at_unique_ticket K j S_vars θ ρ hθ hρ hagree h0 with
        ⟨h0no, _⟩ | ⟨⟨x0, hx0s, h0eq⟩, h0ρ⟩
      · left
        intro x occ
        obtain ⟨r, hr⟩ := occ
        by_cases hr0 : r.val = 0
        · have : r = K.fst := Fin.ext hr0; subst this; exact h0no x hr
        · by_cases hr1 : r.val = 1
          · have : r = K.snd := Fin.ext hr1; subst this; exact htail.1 x hr
          · exact (hpad r hr0 hr1).1 x hr
      · right
        constructor
        · refine ⟨x0, fun y occ hy => ?_⟩
          obtain ⟨r, hr⟩ := occ
          by_cases hr0 : r.val = 0
          · have : r = K.fst := Fin.ext hr0
            subst this
            rw [h0eq] at hr
            exact hr
          · by_cases hr1 : r.val = 1
            · have : r = K.snd := Fin.ext hr1; subst this; exact (htail.1 y hr hy).elim
            · exact ((hpad r hr0 hr1).1 y hr hy).elim
        · rw [eval, Kit.fork]
          congr 1
          funext r
          by_cases hr0 : r.val = 0
          · rw [if_pos hr0]
            have : r = K.fst := Fin.ext hr0; subst this; exact h0ρ
          · by_cases hr1 : r.val = 1
            · rw [if_neg hr0, if_pos hr1]
              have : r = K.snd := Fin.ext hr1; subst this; exact htail.2.trans h1
            · rw [if_neg hr0, if_neg hr1]; exact (hpad r hr0 hr1).2
  | cons t ts ih =>
    simp only [List.cons_append, Kit.seq] at hval ⊢
    cases p with
    | hole i =>
      by_cases hs : S_vars i
      · exfalso
        have : K.ticket j = K.fork t (K.seq (ts ++ K.ticket j :: post)) :=
          (hθ i hs).symm.trans hval
        exact ticket_ne_seq_cons K j (hpre t (.head _)).2 this
      · left
        intro x occ
        cases (show x = i from occ)
        exact hs
    | node g args =>
      rw [eval] at hval
      unfold Kit.fork at hval
      have hg : g = K.f := (Tree.node.inj hval).1
      subst hg
      have hargs := eq_of_heq (Tree.node.inj hval).2
      have h0 : (args K.fst).eval θ = t := by
        have := congrFun hargs K.fst
        simpa [Kit.fst] using this
      have h1 : (args K.snd).eval θ = K.seq (ts ++ K.ticket j :: post) := by
        have := congrFun hargs K.snd
        simpa [Kit.snd] using this
      have h0no : ¬ Subtree (K.ticket j) ((args K.fst).eval θ) := by
        rw [h0]; exact (hpre t (.head _)).1
      have h0res := eval_unchanged_of_no_subtree (K.ticket j) S_vars θ ρ hθ hagree h0no
      have hpad (r : Fin (rank K.f)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
          (∀ x, occurs x (args r) → ¬ S_vars x) ∧ (args r).eval ρ = K.atom := by
        have hr : (args r).eval θ = K.atom := by
          have := congrFun hargs r
          simpa [hr0, hr1] using this
        have hno : ¬ Subtree (K.ticket j) ((args r).eval θ) := by
          rw [hr]; exact ticket_not_subtree_atom K j
        have hres := eval_unchanged_of_no_subtree (K.ticket j) S_vars θ ρ hθ hagree hno
        exact ⟨hres.1, hres.2.trans hr⟩
      rcases ih (fun u mu => hpre u (.tail _ mu)) h1 with
        h1no | ⟨⟨x0, hx0⟩, h1ρ⟩
      · left
        intro x occ
        obtain ⟨r, hr⟩ := occ
        by_cases hr0 : r.val = 0
        · have : r = K.fst := Fin.ext hr0; subst this; exact h0res.1 x hr
        · by_cases hr1 : r.val = 1
          · have : r = K.snd := Fin.ext hr1; subst this; exact h1no x hr
          · exact (hpad r hr0 hr1).1 x hr
      · right
        constructor
        · refine ⟨x0, fun y occ hy => ?_⟩
          obtain ⟨r, hr⟩ := occ
          by_cases hr0 : r.val = 0
          · have : r = K.fst := Fin.ext hr0; subst this; exact (h0res.1 y hr hy).elim
          · by_cases hr1 : r.val = 1
            · have : r = K.snd := Fin.ext hr1; subst this; exact hx0 y hr hy
            · exact ((hpad r hr0 hr1).1 y hr hy).elim
        · rw [eval, Kit.fork]
          congr 1
          funext r
          by_cases hr0 : r.val = 0
          · rw [if_pos hr0]
            have : r = K.fst := Fin.ext hr0; subst this; exact h0res.2.trans h0
          · by_cases hr1 : r.val = 1
            · rw [if_neg hr0, if_pos hr1]
              have : r = K.snd := Fin.ext hr1; subst this; exact h1ρ
            · rw [if_neg hr0, if_neg hr1]; exact (hpad r hr0 hr1).2

private theorem indices6_split (j : Fin 6) :
    ∃ l1 l2 : List (Fin 6),
      indices 6 = l1 ++ j :: l2 ∧ (∀ j' ∈ l1, j ≠ j') ∧ (∀ j' ∈ l2, j ≠ j') := by
  match j with
  | 0 => exact ⟨[], [1, 2, 3, 4, 5], rfl, by decide, by decide⟩
  | 1 => exact ⟨[0], [2, 3, 4, 5], rfl, by decide, by decide⟩
  | 2 => exact ⟨[0, 1], [3, 4, 5], rfl, by decide, by decide⟩
  | 3 => exact ⟨[0, 1, 2], [4, 5], rfl, by decide, by decide⟩
  | 4 => exact ⟨[0, 1, 2, 3], [5], rfl, by decide, by decide⟩
  | 5 => exact ⟨[0, 1, 2, 3, 4], [], rfl, by decide, by decide⟩

private theorem palette_split (j : Fin 6) :
    ∃ pre post : List (Tree rank),
      K.palette = K.seq (pre ++ K.ticket j :: post) ∧
      (∀ t ∈ pre, ¬ Subtree (K.ticket j) t ∧ t ≠ K.tag) ∧
      (∀ t ∈ post, ¬ Subtree (K.ticket j) t ∧ t ≠ K.tag) := by
  obtain ⟨l1, l2, hsplit, hnot1, hnot2⟩ := indices6_split j
  refine ⟨l1.map K.ticket, l2.map K.ticket, ?_, ?_, ?_⟩
  · unfold Kit.palette
    rw [hsplit, List.map_append, List.map_cons]
  · intro t mt
    obtain ⟨j', mj', rfl⟩ := List.mem_map.mp mt
    exact ⟨ticket_not_subtree_ticket K (hnot1 j' mj'), K.ticket_plain j'⟩
  · intro t mt
    obtain ⟨j', mj', rfl⟩ := List.mem_map.mp mt
    exact ⟨ticket_not_subtree_ticket K (hnot2 j' mj'), K.ticket_plain j'⟩

def singleC : Constraint rank (Pins.Idx 2 2) :=
  ⟨hole (Pins.y 2 2), lift K.palette⟩ :: edgeC K repEdge

def singleDMoved : Constraint rank (Pins.Idx 2 2) :=
  Pins.D rank 2 2 ++ [⟨hole (Pins.y 2 2), lift K.palette⟩]

/-- Graph-level verdict-changing misplaced-pin control: with only one copy of the
    palette in the conclusion, y = z cannot pin both repeated-edge inputs to the
    same unique ticket position, so no strategy exists over any signature with Kit. -/
theorem single_palette_conclusion_pin_rejected :
    ¬ One (Pins.U 2 2) (Pins.D rank 2 2) (singleC K) := by
  intro ans
  obtain ⟨B, scope, ⟨θ, active⟩, relevant⟩ := (one_iff K.alphabet _ _ _).mp ans
  have post_iff (g : Pins.Env rank 2 2) :
      Holds (singleC K) g ↔ g (Pins.y 2 2) = K.palette ∧
        ∀ e : Fin 2, g (Pins.h 2 e) = K.pin (g (Pins.x 2 0)) (g (Pins.x 2 1)) := by
    simp [Holds, singleC, edgeC, repEdge, eval, Kit.pin]
  have hused (e : Fin 2) :
      occurs (Pins.h 2 e) (B (Pins.y 2 2)) ∨ occurs (Pins.h 2 e) (B (Pins.z 2 2)) := by
    apply Classical.byContradiction
    intro absent
    let ρ := fun i => if i = Pins.h 2 e then K.atom else θ i
    have same (i : Pins.Idx 2 2) (no : ¬ occurs (Pins.h 2 e) (B i)) :
        read B ρ i = read B θ i := by
      apply congr_eval
      intro j hj
      exact if_neg (show j ≠ Pins.h 2 e from fun eq => no (eq ▸ hj))
    have ok : Holds (Pins.D rank 2 2) (read B ρ) := by
      rw [Pins.pre, same _ (fun occ => absent (.inl occ)), same _ (fun occ => absent (.inr occ))]
      exact (Pins.pre _).mp active
    have edge := ((post_iff _).mp (relevant ρ ok)).2 e
    rw [Pins.copied scope] at edge
    have hatom : ρ (Pins.h 2 e) = K.atom := if_pos rfl
    rw [hatom] at edge
    exact K.atom_ne _ _ edge
  obtain ⟨hpal, hedge⟩ := (post_iff _).mp (relevant θ active)
  have hy_val : (B (Pins.y 2 2)).eval θ = K.palette := hpal
  have hz_val : (B (Pins.z 2 2)).eval θ = K.palette :=
    ((Pins.pre _).mp active).symm.trans hpal
  have h0_eq : θ (Pins.h 2 0) = K.pin (read B θ (Pins.x 2 0)) (read B θ (Pins.x 2 1)) := by
    have := hedge 0; rwa [Pins.copied scope] at this
  have h1_eq : θ (Pins.h 2 1) = K.pin (read B θ (Pins.x 2 0)) (read B θ (Pins.x 2 1)) := by
    have := hedge 1; rwa [Pins.copied scope] at this
  have h0_safe : K.Safe (θ (Pins.h 2 0)) := by
    rcases hused 0 with m | m
    · exact K.safe_occurs m (by rw [hy_val]; exact K.safe_palette)
    · exact K.safe_occurs m (by rw [hz_val]; exact K.safe_palette)
  rw [h0_eq] at h0_safe
  obtain ⟨j, hc1, hc2⟩ := K.safe_pin h0_safe
  have h0_tick : θ (Pins.h 2 0) = K.ticket j := by
    rw [h0_eq, hc1, hc2]; rfl
  have h1_tick : θ (Pins.h 2 1) = K.ticket j := by
    rw [h1_eq, hc1, hc2]; rfl
  let S_vars : Pins.Idx 2 2 → Prop := fun i => i = Pins.h 2 0 ∨ i = Pins.h 2 1
  let ρ : Pins.Env rank 2 2 := fun i =>
    if i = Pins.h 2 0 ∨ i = Pins.h 2 1 then K.atom else θ i
  have hθS : ∀ i, S_vars i → θ i = K.ticket j := by
    rintro i (rfl | rfl)
    · exact h0_tick
    · exact h1_tick
  have hρS : ∀ i, S_vars i → ρ i = K.atom := fun i hi => if_pos hi
  have hagree : ∀ i, ¬ S_vars i → ρ i = θ i := fun i hi => if_neg hi
  obtain ⟨pre, post, hsplit, hpre, hpost⟩ := palette_split K j
  have cy := eval_seq_unique_slot K j S_vars θ ρ hθS hρS hagree pre post hpre hpost
    (hy_val.trans hsplit)
  have cz := eval_seq_unique_slot K j S_vars θ ρ hθS hρS hagree pre post hpre hpost
    (hz_val.trans hsplit)
  have hne01 : Pins.h 2 (0 : Fin 2) ≠ Pins.h 2 (1 : Fin 2) := by decide
  have hy_one : (B (Pins.y 2 2)).eval ρ = K.seq (pre ++ K.atom :: post) := by
    rcases cy with hno | ⟨_, hev⟩
    · exfalso
      rcases cz with hnoz | ⟨⟨x0, hx0⟩, _⟩
      · rcases hused 0 with m | m
        · exact hno _ m (.inl rfl)
        · exact hnoz _ m (.inl rfl)
      · have m0 : occurs (Pins.h 2 0) (B (Pins.z 2 2)) :=
          (hused 0).resolve_left (fun m => hno _ m (.inl rfl))
        have m1 : occurs (Pins.h 2 1) (B (Pins.z 2 2)) :=
          (hused 1).resolve_left (fun m => hno _ m (.inr rfl))
        exact hne01 ((hx0 _ m0 (.inl rfl)).trans (hx0 _ m1 (.inr rfl)).symm)
    · exact hev
  have hz_one : (B (Pins.z 2 2)).eval ρ = K.seq (pre ++ K.atom :: post) := by
    rcases cz with hno | ⟨_, hev⟩
    · exfalso
      rcases cy with hnoy | ⟨⟨x0, hx0⟩, _⟩
      · rcases hused 0 with m | m
        · exact hnoy _ m (.inl rfl)
        · exact hno _ m (.inl rfl)
      · have m0 : occurs (Pins.h 2 0) (B (Pins.y 2 2)) :=
          (hused 0).resolve_right (fun m => hno _ m (.inl rfl))
        have m1 : occurs (Pins.h 2 1) (B (Pins.y 2 2)) :=
          (hused 1).resolve_right (fun m => hno _ m (.inr rfl))
        exact hne01 ((hx0 _ m0 (.inl rfl)).trans (hx0 _ m1 (.inr rfl)).symm)
    · exact hev
  have act_ρ : Holds (Pins.D rank 2 2) (read B ρ) := by
    rw [Pins.pre]
    exact hy_one.trans hz_one.symm
  have edge0 := ((post_iff _).mp (relevant ρ act_ρ)).2 0
  rw [Pins.copied scope] at edge0
  have hatom : ρ (Pins.h 2 0) = K.atom := if_pos (.inl rfl)
  rw [hatom] at edge0
  exact K.atom_ne _ _ edge0

/-- Moving y = K.palette into the premise makes the same single-copy repeated-edge
    instance solvable: y marks slot 0 with h₀ and z marks slot 0 with h₁. -/
theorem single_palette_premise_pin_accepted :
    One (Pins.U 2 2) (singleDMoved K) (edgeC K repEdge) := by
  let pat (e : Fin 2) : Pattern rank (Pins.Idx 2 2) :=
    K.pack ((indices 6).map fun j => if j = 0 then hole (Pins.h 2 e) else lift (K.ticket j))
  let B : Pins.Terms rank 2 2 := fun i =>
    if i.val < 2 then hole i
    else if i.val = 2 then pat 0
    else if i.val = 3 then pat 1
    else if i.val = 4 then lift (K.colour 0)
    else lift (K.colour 1)
  have pat_scope (e : Fin 2) {i : Pins.Idx 2 2} (occ : occurs i (pat e)) : Pins.U 2 2 i := by
    obtain ⟨p, mp, hp⟩ := (K.occurs_pack _ _).mp occ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mp
    split at hp
    · cases (show i = Pins.h 2 e from hp)
      exact e.isLt
    · exact (no_lift _ _ hp).elim
  have scope : Strategy (Pins.U 2 2) B := by
    constructor
    · intro i hi; exact if_pos hi
    · intro j out i occ
      have ge : ¬ j.val < 2 := out
      unfold B at occ
      rw [if_neg ge] at occ
      split at occ
      · have lt := pat_scope 0 occ
        exact ⟨lt, by unfold Pins.U at lt; omega⟩
      · split at occ
        · have lt := pat_scope 1 occ
          exact ⟨lt, by unfold Pins.U at lt; omega⟩
        · split at occ <;> exact (no_lift _ _ occ).elim
  have pat_eval (e : Fin 2) (ρ : Pins.Env rank 2 2) :
      (pat e).eval ρ = K.palette ↔ ρ (Pins.h 2 e) = K.ticket 0 := by
    simp only [pat, Kit.palette, K.eval_pack, List.map_map, Function.comp_def]
    constructor
    · intro eq
      have cell := K.map_inj eq 0 (mem_indices _)
      simpa [eval] using cell
    · intro val
      congr 1
      apply List.map_congr_left
      intro j _
      split
      · rename_i h0; subst h0; simpa [eval] using val
      · exact eval_lift _ _
  have pat_eq (ρ : Pins.Env rank 2 2) :
      (pat 0).eval ρ = (pat 1).eval ρ ↔ ρ (Pins.h 2 0) = ρ (Pins.h 2 1) := by
    simp only [pat, K.eval_pack, List.map_map, Function.comp_def]
    constructor
    · intro eq
      have cell := K.map_inj eq 0 (mem_indices _)
      simpa [eval] using cell
    · intro eq
      congr 1
      apply List.map_congr_left
      intro j _
      split
      · simpa [eval] using eq
      · rfl
  refine (one_iff K.alphabet _ _ _).mpr ⟨B, scope, ?_, ?_⟩
  · let θ : Pins.Env rank 2 2 := fun _ => K.ticket 0
    refine ⟨θ, ?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [eval, read, B, Pins.y, Pins.z]
      exact (pat_eq θ).mpr rfl
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp only [eval, read, B, Pins.y, eval_lift]
        exact (pat_eval 0 θ).mpr rfl
      · cases mem
  · intro ρ act
    have h01 : ρ (Pins.h 2 0) = ρ (Pins.h 2 1) := by
      have := act _ (.head _)
      simp only [eval, read, B, Pins.y, Pins.z] at this
      exact (pat_eq ρ).mp this
    have h0t : ρ (Pins.h 2 0) = K.ticket 0 := by
      have := act _ (.tail _ (.head _))
      simp only [eval, read, B, Pins.y, eval_lift] at this
      exact (pat_eval 0 ρ).mp this
    have h1t : ρ (Pins.h 2 1) = K.ticket 0 := h01.symm.trans h0t
    intro e mem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp mem
    have hx0 : read B ρ (Pins.x 2 0) = K.colour 0 := by
      show eval ρ (lift (K.colour 0)) = K.colour 0
      exact eval_lift _ _
    have hx1 : read B ρ (Pins.x 2 1) = K.colour 1 := by
      show eval ρ (lift (K.colour 1)) = K.colour 1
      exact eval_lift _ _
    simp only [eval, K.eval_pair, eval_lift]
    change read B ρ (Pins.h 2 idx) =
      K.pin (read B ρ (Pins.x 2 0)) (read B ρ (Pins.x 2 1))
    rw [Pins.copied scope, hx0, hx1]
    have hidx : idx = 0 ∨ idx = 1 := by
      rcases idx with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    rcases hidx with rfl | rfl
    · exact h0t
    · exact h1t

/-! ### Control 4: Moving edge equations into the premise accepts every graph -/

theorem edge_in_premise_universal {n m : Nat} (G : Graph n m) :
    One (Pins.U n m) (Pins.D rank n m ++ edgeC K G)
      [⟨hole (Pins.y n m), lift (K.page m)⟩] := by
  let B : Pins.Terms rank n m := fun i =>
    if i.val < m then hole i
    else if i.val = m then lift (K.page m)
    else if i.val = m + 1 then lift (K.page m)
    else lift K.atom
  have scope : Strategy (Pins.U n m) B := by
    constructor
    · intro i hi; exact if_pos hi
    · intro j out i occ
      have ge : ¬ j.val < m := out
      unfold B at occ
      rw [if_neg ge] at occ
      split at occ
      · exact (no_lift _ _ occ).elim
      · split at occ <;> exact (no_lift _ _ occ).elim
  have haty : B (Pins.y n m) = lift (K.page m) := by
    simp [B, Pins.y]
  have hatz : B (Pins.z n m) = lift (K.page m) := by
    simp [B, Pins.z, show ¬ m + 1 < m by omega]
  have hatx (v : Fin n) : B (Pins.x m v) = lift K.atom := by
    have h1 : ¬ (Pins.x m v).val < m := by simp [Pins.x]; omega
    have h2 : (Pins.x m v).val ≠ m := by simp [Pins.x]; omega
    have h3 : (Pins.x m v).val ≠ m + 1 := by simp [Pins.x]; omega
    simp [B, h1, h2, h3]
  refine (one_iff K.alphabet _ _ _).mpr ⟨B, scope, ?_, ?_⟩
  · let θ : Pins.Env rank n m := fun _ => K.pin K.atom K.atom
    refine ⟨θ, ?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [eval, read, haty, hatz]
    · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp mem
      simp only [eval, K.eval_pair, eval_lift]
      change read B θ (Pins.h n idx) =
        K.pin (read B θ (Pins.x m (G.src idx))) (read B θ (Pins.x m (G.dst idx)))
      rw [Pins.copied scope]
      simp [read, hatx, eval_lift, θ]
  · intro ρ _ e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [eval, read, haty, eval_lift]
    · cases mem

example : ¬ PinsData.Answer Controls.ternary loop := (loop_rejected _).2
example : PinsData.Answer Controls.ternary repEdge := (repEdge_accepted _).2
example : ¬ One (Pins.U 2 2) (Pins.D Controls.arity 2 2) (singleC Controls.ternary) :=
  single_palette_conclusion_pin_rejected _
example : One (Pins.U 2 2) (singleDMoved Controls.ternary) (edgeC Controls.ternary repEdge) :=
  single_palette_premise_pin_accepted _
example : One (Pins.U 4 6) (Pins.D Controls.arity 4 6 ++ edgeC Controls.ternary Controls.clique)
    [⟨hole (Pins.y 4 6), lift (Controls.ternary.page 6)⟩] :=
  edge_in_premise_universal _ _

end JCA.Colouring.PinsControls
