import JCA.BinaryTrees

namespace JCA.Binary
open BinaryJCA.OneConstant

variable {V W X : Type}

abbrev Eqn (V : Type) := Bin V × Bin V

def Satisfies (eqns : List (Eqn V)) (θ : V → Raw) :=
  ∀ e ∈ eqns, e.1.sub θ = e.2.sub θ

/-- Every term uses just a, the binary constructor, and variables. -/
def Single (eqns : List (Eqn V)) := ∀ e ∈ eqns, One e.1 ∧ One e.2

structure Row (V : Type) where
  premise : List (Eqn V)
  conclusion : List (Eqn V)

def Row.Single (r : Row V) := Binary.Single r.premise ∧ Binary.Single r.conclusion

theorem pack_sub (ts : List (Bin V)) (θ : V → Bin W) :
    (pack ts).sub θ = pack (ts.map (BinaryJCA.Tree.sub θ)) := by
  induction ts <;> simp_all [pack, generator, BinaryJCA.Tree.sub]

def bundle (eqns : List (Eqn V)) : Eqn V :=
  (pack (eqns.map Prod.fst), pack (eqns.map Prod.snd))

/-- A single equality of packed lists is equivalent to the conjunction
    of the original equalities. Empty lists give the equation a = a. -/
theorem bundle_iff (eqns : List (Eqn V)) (θ : V → Raw) :
    Satisfies [bundle eqns] θ ↔ Satisfies eqns θ := by
  induction eqns with
  | nil => simp [bundle, Satisfies, pack]
  | cons e rest ih =>
    simp only [bundle, Satisfies, List.forall_mem_singleton, List.map_cons, pack,
      BinaryJCA.Tree.sub, BinaryJCA.Tree.fork.injEq, true_and, List.forall_mem_cons] at *
    exact and_congr_right fun _ => ih

theorem Single.bundle {eqns : List (Eqn V)} (ok : Single eqns) :
    Single [Binary.bundle eqns] := by
  simp [Single, Binary.bundle]
  exact ⟨fun _ _ h => (ok _ h).1, fun _ _ h => (ok _ h).2⟩

def Row.packed (r : Row V) : Row V where
  premise := [bundle r.premise]
  conclusion := [bundle r.conclusion]

theorem Row.Single.packed {r : Row V} (ok : r.Single) : r.packed.Single :=
  ⟨ok.1.bundle,ok.2.bundle⟩

def read (p : V → Bin X) (θ : X → Raw) (v : V) := (p v).sub θ

theorem read_one {p : V → Bin X} {θ : X → Raw} (terms : ∀ v, One (p v))
    (values : ∀ x, One (θ x)) (v : V) : One (read p θ v) :=
  one_sub (terms v) (fun x _ => values x)

/-- Both rows use the same tuple of open terms. Their consistency
    witnesses are allowed to use different values of the parameters. -/
structure PatternAnswer (rows : Bool → Row V) (p : V → Bin X) : Prop where
  single : ∀ v, One (p v)
  witness : ∀ b, ∃ θ : X → Raw, (∀ x, One (θ x)) ∧ Satisfies (rows b).premise (read p θ)
  relevant : ∀ b (θ : X → Raw), (∀ x, One (θ x)) →
    Satisfies (rows b).premise (read p θ) → Satisfies (rows b).conclusion (read p θ)

theorem packed_iff (rows : Bool → Row V) (p : V → Bin X) :
    PatternAnswer (fun b => (rows b).packed) p ↔ PatternAnswer rows p := by
  constructor
  · intro ok
    refine ⟨ok.single, ?_, ?_⟩
    · intro b
      obtain ⟨θ,h,w⟩ := ok.witness b
      exact ⟨θ,h,(bundle_iff _ _).mp w⟩
    · intro b θ h pre
      exact (bundle_iff _ _).mp (ok.relevant b θ h ((bundle_iff _ _).mpr pre))
  · intro ok
    refine ⟨ok.single, ?_, ?_⟩
    · intro b
      obtain ⟨θ,h,w⟩ := ok.witness b
      exact ⟨θ,h,(bundle_iff _ _).mpr w⟩
    · intro b θ h pre
      exact (bundle_iff _ _).mpr (ok.relevant b θ h ((bundle_iff _ _).mp pre))

end JCA.Binary
