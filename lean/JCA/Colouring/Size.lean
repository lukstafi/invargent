import JCA.Colouring.PinsForward
import JCA.Colouring.SixForward

/- Count all written occurrences, including every copy of the palette
   and the padding arguments of high-arity constructors. -/
namespace JCA.Colouring
open Pattern
variable {S X Y : Type} {rank : S → Nat} {n m : Nat}

def size : Pattern rank X → Nat
  | .hole _ => 1
  | .node _ args => (List.ofFn fun i => size (args i)).sum + 1

def written (es : Constraint rank X) :=
  (es.map (fun e => size e.lhs + size e.rhs)).sum

def total (k : Nat) (D C : Constraint rank (Fin k)) :=
  k + D.length + C.length + written D + written C

@[simp] theorem size_lift (t : Tree rank) : size (lift t : Pattern rank X) = t.nodes := by
  induction t with
  | node g args ih => simp only [lift,size,Tree.nodes,ih]

private theorem ones (k : Nat) : (List.ofFn fun _ : Fin k => 1).sum = k := by
  induction k with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.sum_cons,ih,Nat.add_comm]

private theorem pad (k : Nat) (le : 2 ≤ k) (a b : Nat) :
    (List.ofFn (fun i : Fin k => if i.val = 0 then a else if i.val = 1 then b else 1)).sum
      + 1 + 1 = a + b + k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm 2 l,List.ofFn_succ,List.ofFn_succ]
  simp [ones]
  omega

theorem sum_of_map (xs : List X) (f : X → Nat) (d : Nat) (h : ∀ x, f x = d) :
    (xs.map f).sum = xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

namespace Kit
variable (K : Kit rank)

@[simp] theorem atom_size : K.atom.nodes = 1 := by
  rw [atom,Tree.nodes]
  have nil (f : Fin (rank K.a) → Nat) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,K.nullary])
  rw [nil]; rfl

theorem fork_size (s t : Tree rank) :
    (K.fork s t).nodes + 1 = s.nodes + t.nodes + rank K.f := by
  rw [fork,Tree.nodes]
  simp only [apply_ite Tree.nodes,atom_size]
  exact pad _ K.branching _ _

theorem pair_size (s t : Pattern rank X) :
    size (K.pair s t) + 1 = size s + size t + rank K.f := by
  rw [pair,size]
  simp only [apply_ite size,size_lift,atom_size]
  exact pad _ K.branching _ _

theorem duplicate (t : Tree rank) (xs : List X) (c : Nat)
    (h : t.nodes = 1 + c) :
    (K.seq (xs.map fun _ => t)).nodes = 1 + xs.length * (c + rank K.f) := by
  induction xs with
  | nil => simp [seq]
  | cons x xs ih =>
    rw [List.map_cons,seq,List.length_cons,Nat.succ_mul]
    have eq := K.fork_size t (K.seq (xs.map fun _ => t))
    omega

theorem repeated (xs : List X) (f : X → Pattern rank Y) (c : Nat)
    (h : ∀ i, size (f i) = 1 + c) :
    size (K.pack (xs.map f)) = 1 + xs.length * (c + rank K.f) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.map_cons,pack,List.length_cons,Nat.succ_mul]
    have eq := K.pair_size (f x) (K.pack (xs.map f))
    have := h x
    omega

theorem two_size : K.two.nodes = 1 + rank K.f := by
  have h := K.fork_size K.atom K.atom
  simp only [atom_size] at h
  unfold two; omega

theorem tag_size : K.tag.nodes = 1 + 2 * rank K.f := by
  have h := K.fork_size K.two K.atom
  rw [two_size,atom_size] at h
  unfold tag; omega

theorem colour_size (i : Fin 3) : (K.colour i).nodes = 1 + i.val * rank K.f := by
  rcases cases3 i with rfl | rfl | rfl
  · simp [colour]
  · simp [colour,two_size]
  · have h := K.fork_size K.atom K.two
    rw [atom_size,two_size] at h
    simp [colour]; omega

theorem raw_size (j : Fin 6) : (K.raw j).nodes =
    1 + (1 + (arc j).1.val + (arc j).2.val) * rank K.f := by
  have h := K.fork_size (K.colour (arc j).1) (K.colour (arc j).2)
  rw [colour_size,colour_size] at h
  simp only [raw,Nat.add_mul,Nat.one_mul]; omega

theorem ticket_size (j : Fin 6) : (K.ticket j).nodes =
    1 + (4 + (arc j).1.val + (arc j).2.val) * rank K.f := by
  change (K.fork K.tag (K.raw j)).nodes = _
  have h := K.fork_size K.tag (K.raw j)
  rw [tag_size,raw_size] at h
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega

end Kit
end JCA.Colouring

namespace JCA.Colouring
open Pattern
variable {S : Type} {rank : S → Nat} {n m : Nat}

theorem six : indices 6 = [0,1,2,3,4,5] := by rfl

namespace Kit
variable (K : Kit rank)

theorem seq_size (ts : List (Tree rank)) :
    (K.seq ts).nodes + ts.length =
      1 + (ts.map Tree.nodes).sum + ts.length * rank K.f := by
  induction ts with
  | nil => simp [seq]
  | cons p ps ih =>
    rw [seq,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    have := K.fork_size p (K.seq ps)
    omega

theorem palette_size : K.palette.nodes = 1 + 42 * rank K.f := by
  have h := K.seq_size ((indices 6).map K.ticket)
  change (K.seq ((indices 6).map K.ticket)).nodes = _
  rw [List.length_map,length_indices,List.map_map] at h
  have sum : ((indices 6).map (Tree.nodes ∘ K.ticket)).sum = 6 + 36 * rank K.f := by
    rw [six]
    simp [ticket_size,arc]
    omega
  rw [sum] at h
  omega

theorem page_size (m : Nat) : (K.page m).nodes = 1 + m * (43 * rank K.f) := by
  rw [page, duplicate K K.palette _ _ K.palette_size,length_indices,
    show 42 * rank K.f + rank K.f = 43 * rank K.f by omega]

end Kit

variable (K : Kit rank) (G : Graph n m)

namespace Pins

theorem written_d : written (D rank n m) = 2 := by rfl

theorem written_c : written (C K G) = 2 + m * (2 + 47 * rank K.f) := by
  rw [C,written,List.map_cons,List.sum_cons,List.map_map]
  simp only [size_lift,K.page_size,Function.comp_def]
  rw [sum_of_map _ _ (2 + 4 * rank K.f) ?_,length_indices]
  · have hy : size (hole (y n m) : Pattern rank (Idx n m)) = 1 := rfl
    rw [hy,show 47 * rank K.f = 43 * rank K.f + 4 * rank K.f by omega]
    simp only [Nat.mul_add]
    omega
  · intro e
    have h := K.pair_size (lift K.tag)
      (K.pair (hole (x m (G.src e))) (hole (x m (G.dst e))))
    have p := K.pair_size (hole (x m (G.src e))) (hole (x m (G.dst e)))
    simp only [size_lift,Kit.tag_size] at h
    have var (i : Idx n m) : size (hole i : Pattern rank (Idx n m)) = 1 := rfl
    simp only [var] at p ⊢
    omega

theorem size_exact :
    total (m+2+n) (D rank n m) (C K G) = n + 8 + m*(4+47*rank K.f) := by
  rw [total,written_d,written_c,(shape K G).1,(shape K G).2,Nat.mul_add,Nat.mul_add]
  omega

end Pins

namespace Six
variable (b : Bool)

theorem written_d : written (D b K n) = 12 + 24 * rank K.f := by
  let entry := fun j => size (hole (h n b j) : Pattern rank (Idx n)) +
    size (K.pair (lift (K.raw j)) (hole (r n)))
  have value (j : Fin 6) : entry j =
      2 + (2 + (arc j).1.val + (arc j).2.val) * rank K.f := by
    have h := K.pair_size (lift (K.raw j)) (hole (r n))
    rw [size_lift,K.raw_size] at h
    have var (i : Idx n) : size (hole i : Pattern rank (Idx n)) = 1 := rfl
    simp only [entry,var,Nat.add_mul,Nat.one_mul] at h ⊢
    omega
  rw [D,written,List.map_map]
  change ((indices 6).map entry).sum = _
  rw [six]
  simp [value,arc]
  omega

theorem written_c : written (C b K G) = 2 + m * (3 * rank K.f) := by
  simp only [C,written,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [K.repeated _ _ (2 * rank K.f) ?_,length_indices,
    show 2 * rank K.f + rank K.f = 3 * rank K.f by omega]
  · have hy : size (hole (y n) : Pattern rank (Idx n)) = 1 := rfl
    rw [hy]; omega
  · intro e
    have h := K.pair_size (K.pair (hole (x b (G.src e))) (hole (x b (G.dst e)))) (hole (r n))
    have p := K.pair_size (hole (x b (G.src e))) (hole (x b (G.dst e)))
    have var (i : Idx n) : size (hole i : Pattern rank (Idx n)) = 1 := rfl
    simp only [var] at p h ⊢
    omega

theorem size_exact :
    total (n+8) (D b K n) (C b K G) = n + 29 + 24*rank K.f + m*(3*rank K.f) := by
  rw [total,written_d,written_c,(shape b K G).1,(shape b K G).2]
  omega

end Six
end JCA.Colouring
