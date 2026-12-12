import InvarGenT.Multi.Size

/- Fix selected bits first, then run the repair search. A small selected
   set can remove all branching from the residual comparisons. -/
namespace InvarGenT.Lattice.Multi

variable {α : Type} [DecidableEq α]

namespace Bits

def overlay (pinned : List α) (a b : Bits α) : Bits α :=
  fun x => if x ∈ pinned then a x else b x

def choices : List α → List (Bits α)
  | [] => [fun _ => false]
  | x :: xs => (choices xs).flatMap fun a => [overlay [x] (fun _ => false) a, a.add x]

theorem choices_length (xs : List α) : (choices xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [choices, Pair.length_flat _ _ 2 (fun _ => rfl), List.length_cons,Nat.pow_succ,ih]

theorem choices_cover (xs : List α) (a : Bits α) :
    ∃ b ∈ choices xs, overlay xs b a = a := by
  induction xs with
  | nil =>
    refine ⟨_,.head _,?_⟩
    funext x
    simp [overlay]
  | cons x xs ih =>
    obtain ⟨b,mb,same⟩ := ih
    rw [choices]
    have outside (y : α) (h : y ∈ xs) : b y = a y := by
      have eq := congrFun same y
      simpa [overlay,h] using eq
    cases ex : a x with
    | false =>
      refine ⟨_, List.mem_flatMap.mpr ⟨b,mb,.head _⟩, ?_⟩
      funext y
      by_cases eq : y = x
      · subst y; simp [overlay,ex]
      · by_cases m : y ∈ xs
        · simp [overlay,eq,m,outside y m]
        · simp [overlay,eq,m]
    | true =>
      refine ⟨_, List.mem_flatMap.mpr ⟨b,mb,.tail _ (.head _)⟩, ?_⟩
      funext y
      by_cases eq : y = x
      · subst y; simp [overlay,add,ex]
      · by_cases m : y ∈ xs
        · simp [overlay,eq,m,add,outside y m]
        · simp [overlay,eq,m]

end Bits

namespace Circuit

def pin (xs : List α) (a : Bits α) : Circuit α → Circuit α
  | .bit x => if x ∈ xs then .lit (a x) else .bit x
  | .lit b => .lit b
  | .both l r => .both (pin xs a l) (pin xs a r)
  | .either l r => .either (pin xs a l) (pin xs a r)

theorem pin_read (xs : List α) (a b : Bits α) (t : Circuit α) :
    (t.pin xs a).read b = t.read (Bits.overlay xs a b) := by
  induction t with
  | bit x => by_cases m : x ∈ xs <;> simp [pin,read,Bits.overlay,m]
  | lit => rfl
  | both | either => simp_all [pin,read]

theorem pin_support (xs : List α) (a : Bits α) (t : Circuit α) {x : α}
    (m : x ∈ (t.pin xs a).support) : x ∈ t.support ∧ x ∉ xs := by
  induction t with
  | bit y =>
    by_cases h : y ∈ xs
    · simp [pin,support,h] at m
    · simp [pin,support,h] at m
      exact m.symm ▸ ⟨List.mem_cons_self ..,h⟩
  | lit => contradiction
  | both l r ih jh | either l r ih jh =>
    rw [pin,support] at m
    rcases List.mem_append.mp m with hl | hr
    · exact ⟨List.mem_append_left _ (ih hl).1,(ih hl).2⟩
    · exact ⟨List.mem_append_right _ (jh hr).1,(jh hr).2⟩

end Circuit

namespace System
variable (S : System α)

def pin (xs : List α) (a : Bits α) : System α :=
  ⟨S.rules.map fun r => ⟨r.lhs.pin xs a,r.rhs.pin xs a⟩⟩

theorem pin_iff (xs : List α) (a b : Bits α) :
    (S.pin xs a).Models b ↔ S.Models (Bits.overlay xs a b) := by
  simp [Models,pin,Rule.holds,Circuit.pin_read]

def residual (xs pins : List α) := xs.filter fun x => decide (x ∉ pins)

theorem pin_covered {xs : List α} (h : S.Covered xs) (pins : List α) (a : Bits α) :
    (S.pin pins a).Covered (residual xs pins) := by
  intro r m x mx
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,free⟩ := s.rhs.pin_support pins a mx
  exact List.mem_filter.mpr ⟨h _ ms _ mem,decide_eq_true free⟩

def solvePinned (xs pins : List α) :=
  (Bits.choices pins).findSome? fun a =>
    Bits.overlay pins a <$> (S.pin pins a).solve (residual xs pins)

variable {S} {xs pins : List α} {f : Bits α}

theorem pinned_sound (ok : S.solvePinned xs pins = some f) : S.Models f := by
  obtain ⟨a,_,yes⟩ := picked ok
  obtain ⟨b,sol,rfl⟩ := Option.map_eq_some.mp yes
  exact (S.pin_iff ..).mp (sound sol)

theorem pinned_complete (cover : S.Covered xs) (pins : List α) :
    (S.solvePinned xs pins).isSome ↔ ∃ a, S.Models a := by
  constructor
  · intro ok
    obtain ⟨_,mem⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,pinned_sound mem⟩
  · rintro ⟨a,m⟩
    obtain ⟨b,mb,same⟩ := Bits.choices_cover pins a
    have model : (S.pin pins b).Models a := (S.pin_iff ..).mpr (by rwa [same])
    have win := (complete (S.pin_covered cover pins b)).mpr ⟨_,model⟩
    cases eq : S.solvePinned xs pins with
    | some => rfl
    | none =>
      have no := List.findSome?_eq_none_iff.mp eq b mb
      have empty := congrArg Option.isSome no
      rw [Option.isSome_map,win] at empty
      contradiction

end System
end InvarGenT.Lattice.Multi
