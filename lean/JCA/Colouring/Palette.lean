import JCA.Colouring.Base

namespace JCA.Colouring
open Pattern
variable {S X : Type} {rank : S → Nat} {m n : Nat}

namespace Kit
variable (K : Kit rank)

def two := K.fork K.atom K.atom

def colour : Fin 3 → Tree rank
  | 0 => K.atom
  | 1 => K.two
  | 2 => K.fork K.atom K.two

def tag := K.fork K.two K.atom

def pin (s t : Tree rank) := K.fork K.tag (K.fork s t)

def ticket (j : Fin 6) := K.pin (K.colour (arc j).1) (K.colour (arc j).2)

def palette := K.seq ((indices 6).map K.ticket)

def page (m : Nat) := K.seq ((indices m).map fun _ => K.palette)

theorem cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem different (i j : Fin 3) (h : K.colour i = K.colour j) : i = j := by
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;>
    first | rfl | simp [colour,two] at h
  · exact (K.atom_ne _ _ (K.inj h).2).elim
  · exact (K.fork_ne _ _ (K.inj h).2).elim

open Classical in
noncomputable def decode (v : Tree rank) : Fin 3 :=
  if h : ∃ j, K.colour j = v then h.choose else 0

@[simp] theorem decode_colour (j : Fin 3) : K.decode (K.colour j) = j := by
  have h : ∃ i, K.colour i = K.colour j := ⟨j,rfl⟩
  rw [decode,dif_pos h]
  exact K.different _ _ h.choose_spec

def ValidPair (s t : Tree rank) : Prop :=
  ∃ j, s = K.colour (arc j).1 ∧ t = K.colour (arc j).2

theorem extract (G : Graph n m) (value : Fin n → Tree rank)
    (ok : ∀ e, K.ValidPair (value (G.src e)) (value (G.dst e))) : G.Colourable := by
  refine ⟨fun i => K.decode (value i),?_⟩
  intro e
  obtain ⟨j,l,r⟩ := ok e
  simpa [l,r] using arc_diff j

/-- A local test at every subterm. A subterm headed by the tag must
    spell out the endpoint colours of one of the six allowed arcs. -/
def Safe : Tree rank → Prop
  | .node g args =>
    (∀ s t, K.pin s t = .node g args → K.ValidPair s t) ∧ ∀ i, Safe (args i)

theorem safe_pin {s t : Tree rank} (h : K.Safe (K.pin s t)) : K.ValidPair s t :=
  h.1 s t rfl

theorem safe_occurs {p : Pattern rank X} {x : X} {θ : X → Tree rank}
    (mem : occurs x p) (h : K.Safe (p.eval θ)) : K.Safe (θ x) := by
  induction p with
  | hole i =>
    cases (show x = i from mem)
    exact h
  | node g args ih =>
    obtain ⟨j,occ⟩ := mem
    exact ih j occ (h.2 j)

theorem safe_atom : K.Safe K.atom := by
  constructor
  · intro s t eq
    exact (K.fork_ne _ _ eq).elim
  · intro j
    have := K.nullary
    have := j.isLt
    omega

theorem safe_fork {p q : Tree rank} (a : K.Safe p) (b : K.Safe q)
    (root : ∀ s t, K.pin s t = K.fork p q → K.ValidPair s t) : K.Safe (K.fork p q) := by
  refine ⟨root,?_⟩
  intro j
  dsimp only
  split
  · exact a
  · split
    · exact b
    · exact K.safe_atom

theorem plain {p q : Tree rank} (a : K.Safe p) (b : K.Safe q) (ne : p ≠ K.tag) :
    K.Safe (K.fork p q) :=
  K.safe_fork a b (fun _ _ h => (ne (K.inj h).1.symm).elim)

theorem atom_plain : K.atom ≠ K.tag := K.atom_ne _ _
theorem two_plain : K.two ≠ K.tag := fun e => K.atom_ne _ _ (K.inj e).1
theorem safe_two : K.Safe K.two := K.plain K.safe_atom K.safe_atom K.atom_plain

theorem safe_colour (i : Fin 3) : K.Safe (K.colour i) := by
  rcases cases3 i with rfl | rfl | rfl
  · exact K.safe_atom
  · exact K.safe_two
  · exact K.plain K.safe_atom K.safe_two K.atom_plain

theorem colour_plain (i : Fin 3) : K.colour i ≠ K.tag := by
  rcases cases3 i with rfl | rfl | rfl
  · exact K.atom_plain
  · exact K.two_plain
  · exact fun e => K.atom_ne _ _ (K.inj e).1

theorem safe_ticket (j : Fin 6) : K.Safe (K.ticket j) := by
  apply K.safe_fork (K.plain K.safe_two K.safe_atom K.two_plain)
    (K.plain (K.safe_colour _) (K.safe_colour _) (K.colour_plain _))
  intro s t eq
  exact ⟨j,K.inj (K.inj eq).2⟩

theorem ticket_plain (j : Fin 6) : K.ticket j ≠ K.tag :=
  fun e => K.two_plain (K.inj e).1.symm

theorem safe_seq (ts : List (Tree rank))
    (ok : ∀ t ∈ ts, K.Safe t ∧ t ≠ K.tag) : K.Safe (K.seq ts) := by
  induction ts with
  | nil => exact K.safe_atom
  | cons t ts ih =>
    obtain ⟨a,ne⟩ := ok t (.head _)
    exact K.plain a (ih (fun u h => ok u (.tail _ h))) ne

theorem safe_palette : K.Safe K.palette := by
  apply K.safe_seq
  intro p mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨K.safe_ticket j,K.ticket_plain j⟩

theorem palette_plain : K.palette ≠ K.tag := by
  intro eq
  have h : K.ticket 0 = K.two := (K.inj (show K.fork (K.ticket 0) _ = K.fork K.two K.atom
    from eq)).1
  exact K.atom_plain (K.inj h).1.symm

theorem safe_page (m : Nat) : K.Safe (K.page m) := by
  apply K.safe_seq
  intro p mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨K.safe_palette,K.palette_plain⟩

end Kit

namespace MarkedPage
variable (K : Kit rank) (edge : Fin m → X)

/-- Exactly one entry of each palette is replaced. -/
def entry (e : Fin m) (j i : Fin 6) : Pattern rank (X) :=
  if i = j then hole (edge e) else lift (K.ticket i)

def body (choice : Fin m → Fin 6) : Pattern rank (X) :=
  K.pack ((indices m).map fun e =>
    K.pack ((indices 6).map (entry K edge e (choice e))))

theorem body_scope (choice : Fin m → Fin 6) {i : X}
    (occ : occurs i (body K edge choice)) : ∃ e, i = edge e := by
  obtain ⟨p,mem,hp⟩ := (K.occurs_pack _ _).mp occ
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨q,mq,hq⟩ := (K.occurs_pack _ _).mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mq
  unfold entry at hq
  split at hq
  · exact ⟨e, hq⟩
  · exact (no_lift _ _ hq).elim

theorem marked (choice : Fin m → Fin 6) (θ : X → Tree rank) :
    (body K edge choice).eval θ = K.page m ↔ ∀ e, θ (edge e) = K.ticket (choice e) := by
  simp only [body, Kit.page, Kit.palette, K.eval_pack, List.map_map, Function.comp_def]
  constructor
  · intro eq e
    have row := K.map_inj eq e (mem_indices e)
    have cell := K.map_inj row (choice e) (mem_indices _)
    simpa [entry,eval] using cell
  · intro values
    congr 1
    apply List.map_congr_left
    intro e _
    congr 1
    apply List.map_congr_left
    intro j _
    unfold entry
    split
    · rename_i h
      subst j
      exact values e
    · exact eval_lift _ _

end MarkedPage
end JCA.Colouring
