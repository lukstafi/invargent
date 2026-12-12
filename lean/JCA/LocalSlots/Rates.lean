import JCA.LocalSlots.Compiler
import JCA.LocalSlots.Uniform

namespace JCA.LocalSlots.Rates
open Programs Ranked Restricted

variable {S X : Type} {r : S → Nat} {k p d n : Nat}

def Exact (k p d n : Nat) :=
  (Machine.reader (train k p d n)).Recognizes d

theorem converges (k p d : Nat) : ∃ n, ∀ m, n ≤ m → Exact k p d m :=
  Learn.eventually_exact (Ranked.rank k p) (syms k p) d

variable (A : Key r k p) (P : Program r X) [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)] (symbols : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)

theorem early (sep : NoCross P) (h : A.run P (train k p d n) = true) :
    Core.Inhabits P symbols Γ inv := by
  have raw := Learn.early _ (syms k p) (examples k p d) n (A.separate P sep) h
  exact (A.rename_iff P symbols Γ inv).mpr
    ((Equivalence.raw (syms k p) Γ inv _).mp raw)

theorem works (e : Exact k p d n) (sep : NoCross P) (ht : Bounded P d) :
    A.run P (train k p d n) = true ↔ Core.Inhabits P symbols Γ inv := by
  refine ⟨early A P symbols Γ inv sep,fun h => ?_⟩
  have typed := (A.rename_iff P symbols Γ inv).mp h
  have raw := (Equivalence.raw _ _ _ _).mpr typed
  obtain ⟨_,_,ok⟩ := (exists_iff _ _ _ _).mpr typed
  have hidden := clear_of_accept _ ok
  have run := (e _ (A.separate P sep) (A.bounded P ht) hidden).mpr raw
  rw [Key.run,Machine.run,(clear_iff _).mpr hidden,Bool.true_and]
  simp only [Reader.run,Reader.scan,stream,List.foldr_map] at run
  exact run

theorem semi (sep : NoCross P) (ht : Bounded P d) :
    (∃ n, A.run P (train k p d n) = true) ↔ Core.Inhabits P symbols Γ inv := by
  obtain ⟨m,h⟩ := converges k p d
  exact ⟨fun ⟨_,f⟩ => early A P symbols Γ inv sep f,
    fun ans => ⟨m,(works A P symbols Γ inv (h m (Nat.le_refl _)) sep ht).mpr ans⟩⟩

variable {J Z : Type} [DecidableEq J] [DecidableEq Z] [DecidableEq X]
    (M : Chains.System J Z X)

def fixed : Key Tagged.rank 4 2 :=
  Ranked.number Tagged.alphabet (Nat.le_refl _) Tagged.binary

/-- A uniform stopping rule at a fixed maximum rank of two would
    decide SREU by this executable test. -/
def deep (rate : Nat → Nat) :=
  letI := Uniform.separateEq M.compile
  letI := Uniform.separateParamEq M.compile
  let B := Separate.compile M
  fixed.run B (train 4 2 (Uniform.depth B) (rate (Uniform.depth B)))

theorem deep_iff {rate : Nat → Nat} (e : ∀ d, Exact 4 2 d (rate d)) :
    deep M rate = true ↔ ∃ u, M.Solves u := by
  letI := Uniform.separateEq M.compile
  letI := Uniform.separateParamEq M.compile
  obtain ⟨sep,_,h⟩ := Separate.reduction M (fun _ _ => False) (fun _ => True)
  exact (works fixed _ _ _ _ (e _) sep (Uniform.within _)).trans h

def degree (r : Shallow.Spec.Sig → Nat) :=
  (Shallow.Spec.syms.items.map r).foldr max 0

def variableRank (r : Shallow.Spec.Sig → Nat) : Key r 5 (degree r) :=
  Ranked.number Shallow.Spec.syms (by decide)
    (fun s => le_max (List.mem_map.mpr ⟨_,Shallow.Spec.syms.complete s,rfl⟩))

/-- The analogous test with fixed height three, over five symbols. -/
def wide (rate : Nat → Nat) :=
  let B := Shallow.spec M.compile
  letI := Uniform.fieldEq B
  letI := Uniform.paramEq B
  (variableRank B.rank).run B.program (train 5 (degree B.rank) 3 (rate (degree B.rank)))

theorem wide_iff {rate : Nat → Nat} (e : ∀ p, Exact 5 p 3 (rate p)) :
    wide M rate = true ↔ ∃ u, M.Solves u := by
  letI := Uniform.fieldEq (Shallow.spec M.compile)
  letI := Uniform.paramEq (Shallow.spec M.compile)
  obtain ⟨sep,_,ht,h,_⟩ := Shallow.reduction M (fun _ _ => False) (fun _ => True)
  exact (works (variableRank _) _ _ _ _ (e _) sep ht).trans h

end JCA.LocalSlots.Rates
