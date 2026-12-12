import «round-25-marker»

/- FSCD Appendix B. Wrappers W₁,...,Wₘ have tags 0,...,m-1.
   Every ranked symbol, including the list constructors, has a tag ≥ m.
   Mode k asks for W_{k+1}, except that mode m reads a ranked symbol. -/
namespace JCA.Binary
open BinaryJCA BinaryJCA.OneConstant JCA.BinaryMarker

structure Layout (S : Type) where
  m : Nat
  positive : 0 < m
  bound : Nat
  letters : List S
  complete : ∀ g, g ∈ letters
  tag : S → Nat
  disjoint : ∀ g, m ≤ tag g
  small : ∀ g, tag g < bound
  unique : ∀ {g h}, tag g = tag h → g = h
  arity : S → Nat
  room : m ≤ bound

/-- The decoder can evaluate directly in an algebra. The default in an
    intermediate mode will be the right side of the corresponding rule. -/
structure Algebra (S A : Type) where
  fallback : Nat → A
  op : S → List A → A

abbrev Observations (A : Type) := Nat → Nat → Option (List (Nat → A))

variable {S A B X : Type} (L : Layout S) (M : Algebra S A)

def scan (seen : Observations A) (k : Nat) : List S → A
  | [] => M.fallback k
  | g :: rest =>
    match seen (L.tag g) (L.arity g) with
    | none => scan seen k rest
    | some xs => M.op g (xs.map (fun x => x 0))

def action : DecoderStep Nat A := fun k seen =>
  if k < L.m then
    match seen k 1 with
    | some [x] => x (k+1)
    | _ => M.fallback k
  else scan L M seen k L.letters

def decode (t : Tree X) (k : Nat) := interpret L.bound (action L M) t k

def see (t : Tree X) : Observations A :=
  fun i n => (parse L.bound i n t).map (List.map (decode L M))

theorem decode_step (t : Tree X) (k : Nat) : decode L M t k = action L M k (see L M t) := by
  unfold decode
  rw [interpret.eq_1]
  congr 1
  funext i arity
  unfold see decode
  split <;> simp_all

theorem scan_miss (seen : Observations A) (k : Nat)
    (miss : ∀ g, seen (L.tag g) (L.arity g) = none) (gs : List S) :
    scan L M seen k gs = M.fallback k := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [scan, miss, ih]

theorem scan_hit (seen : Observations A) (k : Nat) (g : S) (xs : List (Nat → A))
    (hit : seen (L.tag g) (L.arity g) = some xs)
    (miss : ∀ h, h ≠ g → seen (L.tag h) (L.arity h) = none)
    (gs : List S) (mem : g ∈ gs) :
    scan L M seen k gs = M.op g (xs.map (fun x => x 0)) := by
  induction gs with
  | nil => contradiction
  | cons h gs ih =>
    by_cases eq : h = g
    · subst h; simp [scan, hit]
    · rw [scan, miss h eq]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

theorem decode_none (t : Tree X) (noneSeen : ∀ i n, parse L.bound i n t = none) (k : Nat) :
    decode L M t k = M.fallback k := by
  rw [decode_step]
  unfold action
  split
  · simp [see, noneSeen]
  · exact scan_miss L M _ _ (by simp [see, noneSeen]) _

@[simp] theorem decode_atom (k : Nat) : decode L M (.a : Tree X) k = M.fallback k :=
  decode_none L M _ (fun _ _ => rfl) _

@[simp] theorem decode_mark (tag payload : Tree X) (k : Nat) :
    decode L M (mark tag payload) k = M.fallback k :=
  decode_none L M _ (marked_unreadable _ _ _) _

theorem decode_patch (i : Nat) (xs : List (Tree X)) (u : Tree X)
    (neutral : state L.bound u = .opaque) (k : Nat) :
    decode L M (patched i xs u) k = decode L M (makeMacro i xs) k := by
  rw [decode_step, decode_step]
  congr 1
  funext a b
  simp only [see, patch_parse _ _ _ _ _ neutral]

theorem parse_other {i j : Nat} (hi : i < L.bound) (ne : i ≠ j)
    (n : Nat) (xs : List (Tree X)) :
    parse L.bound j n (makeMacro i xs) = none := by
  simp [makeMacro, parse, label_state _ _ hi, ne]

theorem decode_wrapper {i : Nat} (hi : i < L.m) (t : Tree X) :
    decode L M (makeMacro i [t]) i = decode L M t (i+1) := by
  have small : i < L.bound := Nat.lt_of_lt_of_le hi L.room
  rw [decode_step]
  simp only [action, if_pos hi, see, show parse L.bound i 1 (makeMacro i [t]) = some [t]
    from parse_make _ _ small [t]]
  rfl

theorem wrong_mode {i : Nat} (hi : i < L.m) (t : Tree X) (k : Nat) (ne : i ≠ k) :
    decode L M (makeMacro i [t]) k = M.fallback k := by
  have small : i < L.bound := Nat.lt_of_lt_of_le hi L.room
  rw [decode_step]
  unfold action
  split
  · simp [see, parse_other L small ne]
  · apply scan_miss
    intro g
    have diff : i ≠ L.tag g := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (L.disjoint g))
    simp [see, parse_other L small diff]

theorem decode_letter (g : S) (xs : List (Tree X)) (len : xs.length = L.arity g) :
    decode L M (makeMacro (L.tag g) xs) L.m = M.op g (xs.map (fun t => decode L M t 0)) := by
  rw [decode_step]
  simp only [action, Nat.lt_irrefl, if_false]
  have hit : see L M (makeMacro (L.tag g) xs) (L.tag g) (L.arity g) =
      some (xs.map (decode L M)) := by
    unfold see
    rw [← len, parse_make _ _ (L.small g)]
    rfl
  have miss (h : S) (ne : h ≠ g) :
      see L M (makeMacro (L.tag g) xs) (L.tag h) (L.arity h) = none := by
    have diff : L.tag g ≠ L.tag h := fun eq => ne (L.unique eq.symm)
    simp [see, parse_other L (L.small g) diff]
  rw [scan_hit L M _ _ _ _ hit miss _ (L.complete g), List.map_map]
  rfl

end JCA.Binary

namespace JCA.Binary
open BinaryJCA BinaryJCA.OneConstant JCA.BinaryMarker

variable {S A B X : Type} (L : Layout S) {M : Algebra S A} {N : Algebra S B}

/-- The quotient projection must also commute with decoding *arbitrary*
    binary input, including malformed macros in the data coordinates. -/
structure Hom (M : Algebra S A) (N : Algebra S B) (f : A → B) : Prop where
  fallback : ∀ k, f (M.fallback k) = N.fallback k
  op : ∀ g xs, f (M.op g xs) = N.op g (xs.map f)

def mapSeen (f : A → B) (o : Observations A) : Observations B :=
  fun i arity => (o i arity).map (List.map fun child mode => f (child mode))

variable {f : A → B}

theorem Hom.scan (h : Hom M N f) (o : Observations A) (k : Nat) (gs : List S) :
    f (Binary.scan L M o k gs) = Binary.scan L N (mapSeen f o) k gs := by
  induction gs with
  | nil => exact h.fallback k
  | cons g gs ih =>
    simp only [Binary.scan, mapSeen]
    cases o (L.tag g) (L.arity g) with
    | none => exact ih
    | some xs => simp [h.op, Function.comp_def]

theorem Hom.action (h : Hom M N f) (o : Observations A) (k : Nat) :
    f (Binary.action L M k o) = Binary.action L N k (mapSeen f o) := by
  unfold Binary.action
  split
  · unfold mapSeen
    cases o k 1 with
    | none => exact h.fallback k
    | some xs =>
      cases xs with
      | nil => exact h.fallback k
      | cons x xs =>
        cases xs with
        | nil => rfl
        | cons => exact h.fallback k
  · exact h.scan L o k _

theorem Hom.decode (h : Hom M N f) (t : Tree X) (k : Nat) :
    f (Binary.decode L M t k) = Binary.decode L N t k := by
  induction t, k using interpret.induct L.bound with
  | case1 t k ih =>
    rw [decode_step, decode_step, h.action L]
    congr 1
    funext i n
    simp only [mapSeen, see]
    cases eq : parse L.bound i n t with
    | none => rfl
    | some xs =>
      simp only [Option.map, List.map_map, Option.some.injEq]
      apply List.map_congr_left
      intro u mem
      funext mode
      exact ih i n xs eq ⟨u,mem⟩ mode

def wrap (start : Nat) : Nat → Tree X → Tree X
  | 0, t => t
  | n+1, t => makeMacro start [wrap (start+1) n t]

theorem decode_wrap (M : Algebra S A) (i n : Nat) (endAt : i+n ≤ L.m) (t : Tree X) :
    decode L M (wrap i n t) i = decode L M t (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [wrap, decode_wrapper L M (by omega), ih _ (by omega)]
    congr 1
    omega

/-- The encoding of a ranked application, with the first j wrappers removed. -/
def suffix (j : Nat) (g : S) (xs : List (Tree X)) :=
  wrap j (L.m-j) (makeMacro (L.tag g) xs)

theorem decode_suffix (M : Algebra S A) {j : Nat} (hj : j ≤ L.m)
    (g : S) (xs : List (Tree X)) (len : xs.length = L.arity g) :
    decode L M (suffix L j g xs) j = M.op g (xs.map fun u => decode L M u 0) := by
  unfold suffix
  rw [decode_wrap L M _ _ (by omega), Nat.add_sub_of_le hj, decode_letter L M _ _ len]

theorem suffix_root {j : Nat} (hj : j < L.m) (g : S) (xs : List (Tree X)) :
    suffix L j g xs = makeMacro j [suffix L (j+1) g xs] := by
  unfold suffix
  rw [show L.m-j = L.m-(j+1)+1 by omega, wrap]

end JCA.Binary
