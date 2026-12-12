import InvarGenT.Symbolic.Hoist

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

/-- An atom operation may decline a substitution, e.g. on coefficient
    overflow. Its correctness obligation covers successful results only. -/
structure Replace (b : Binding L) where
  atom : L.Atom → Option L.Atom
  sound : ∀ a a', atom a = some a' → ∀ w ρ, L.holds w ρ a' ↔ L.holds w (b.put w ρ) a
  stable : Bool
  fixed : stable → ∀ w v ρ, b.value w ρ = b.value v ρ

namespace Replace
variable {b : Binding L} (r : Replace b)

def premises (r : Replace b) : List L.Atom → Option (List L.Atom)
  | [] => some []
  | a :: as => List.cons <$> r.atom a <*> r.premises as

theorem premises_iff {as cs : List L.Atom} (eq : r.premises as = some cs)
    (w : L.World) (ρ : Values L) : atoms w ρ cs ↔ atoms w (b.put w ρ) as := by
  induction as generalizing cs with
  | nil => simp [premises] at eq; subst cs; simp [atoms]
  | cons a as ih =>
    cases ha : r.atom a <;> cases hs : r.premises as <;> simp [premises,ha,hs,Seq.seq] at eq
    subst cs
    simp only [atoms,List.forall_mem_cons]
    exact and_congr (r.sound _ _ ha w ρ) (ih hs)

def clear (b : Binding L) (xs : List Name) : Bool :=
  !xs.contains b.name && b.reads.all (fun y => !xs.contains y)

theorem clear_iff (xs : List Name) : clear b xs ↔ b.Clear xs := by
  simp [clear,Binding.Clear]

/-- Shadowing stops a substitution. At a change of world an unstable
    value must stay outside, unless its name is unused. -/
def apply (r : Replace b) : Form L → Option (Form L)
  | .top => some .top
  | .atom a => Form.atom <$> r.atom a
  | .and p q => Form.and <$> r.apply p <*> r.apply q
  | .imp ps p => Form.imp <$> r.premises ps <*> r.apply p
  | .all xs p =>
    if b.name ∈ xs then some (.all xs p)
    else if clear b xs then Form.all xs <$> r.apply p else none
  | .ex xs p =>
    if b.name ∈ xs then some (.ex xs p)
    else if clear b xs then Form.ex xs <$> r.apply p else none
  | .satEx xs p =>
    if b.name ∉ (Form.satEx xs p).free then some (.satEx xs p)
    else if clear b xs && r.stable then Form.satEx xs <$> r.apply p else none

theorem unused {p : Form L} (absent : b.name ∉ p.free) (w : L.World) (ρ : Values L) :
    Holds w ρ p ↔ Holds w (b.put w ρ) p := by
  apply Form.agree
  intro x m
  exact (set_away (x := b.name) (y := x) ρ (b.value w ρ) (fun e => absent (e ▸ m))).symm

theorem apply_iff {p q : Form L} (eq : r.apply p = some q) (w : L.World) (ρ : Values L) :
    Holds w ρ q ↔ Holds w (b.put w ρ) p := by
  induction p generalizing q w ρ with
  | top => simp [apply] at eq; subst q; rfl
  | atom a =>
    cases ha : r.atom a <;> simp [apply,ha] at eq
    subst q; exact r.sound _ _ ha w ρ
  | and p s ih jh =>
    cases hp : r.apply p <;> cases hs : r.apply s <;> simp [apply,hp,hs,Seq.seq] at eq
    subst q; exact and_congr (ih hp w ρ) (jh hs w ρ)
  | imp ps p ih =>
    cases hm : r.premises ps <;> cases hp : r.apply p <;> simp [apply,hp,hm,Seq.seq] at eq
    subst q; exact imp_congr (r.premises_iff hm w ρ) (ih hp w ρ)
  | all xs p ih | ex xs p ih =>
    rw [apply] at eq
    split at eq
    · rename_i mem
      cases eq
      apply unused
      simp [free,mem]
    split at eq
    · rename_i ok
      cases hp : r.apply p <;> simp [hp] at eq
      subst q
      first | apply forall_congr' | apply exists_congr
      intro τ
      exact (ih hp w (write xs ρ τ)).trans (by rw [b.commutes (clear_iff _ |>.mp ok)]; rfl)
    · contradiction
  | satEx xs p ih =>
    rw [apply] at eq
    split at eq
    · rename_i absent
      cases eq; exact unused absent w ρ
    split at eq
    · rename_i ok
      obtain ⟨cl,st⟩ := Bool.and_eq_true _ _ |>.mp ok
      cases hp : r.apply p <;> simp [hp] at eq
      subst q
      refine exists_congr fun v => exists_congr fun τ => (ih hp v (write xs ρ τ)).trans ?_
      have same : b.put v ρ = b.put w ρ := by rw [Binding.put,Binding.put,r.fixed st v w]
      rw [b.commutes ((clear_iff _).mp cl),same]; rfl
    · contradiction

theorem one_point {xs : List Name} (distinct : b.name ∉ xs) (acyclic : b.name ∉ b.reads)
    {p q : Form L} (eq : r.apply p = some q) (w : L.World) (ρ : Values L) :
    Holds w ρ (.ex xs q) ↔ Holds w ρ (.ex (b.name :: xs) (.and (.atom b.equation) p)) := by
  rw [b.solve distinct acyclic,holds_ex]
  exact exists_congr fun τ => r.apply_iff eq w (write xs ρ τ)

end Replace
end InvarGenT.Symbolic
