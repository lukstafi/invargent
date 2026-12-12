import JCA.Programs.Core

namespace JCA.Programs.Core
open Pattern InvarGenT

noncomputable section
variable {S X H : Type} {r : S → Nat} (P : Program r X) (symbols : Roster S)

theorem typed_iff (g : P.Indices) (t : P.Ty) (Γ : Env) (inv : Invariant) :
    Typed inv false Γ (expr P symbols) (encode P symbols (P.arrow (P.T g) t)) ↔
    ∀ i b, g = P.introIndices i b → t = P.R ∧ ∃ c, P.useIndices i c = b := by
  rw [expr,arrow]
  constructor
  · intro h i
    cases h with
    | abs clauses =>
      cases i
      · exact (clause_iff P symbols false g t Γ inv).mp (clauses 0)
      · exact (clause_iff P symbols true g t Γ inv).mp (clauses 1)
  · intro h
    exact .abs fun j => (clause_iff P symbols (row j) g t Γ inv).mpr (h _)

theorem typed_fit (s t : P.Ty) (Γ : Env) (inv : Invariant)
    (h : Typed inv false Γ (expr P symbols) (encode P symbols (P.arrow s t))) :
    ∃ g, s = P.T g := by
  rw [expr,arrow] at h
  cases h with
  | abs arms =>
    cases arms 0 with
    | arm fit _ =>
      rcases fit with no | yes
      · cases no
      rw [← Pat.down_iff] at yes
      simp only [pat,Pat.down,Formula.Holds] at yes
      obtain ⟨a,eq,_⟩ := yes
      exact ⟨a,((injective P symbols).mp eq).symm⟩

/-- All instances are well typed. Each arm must have a match at some
    instance, but the two arm witnesses may differ. -/
def LiveType (Γ : Env) (inv : Invariant) (s t : P.Term H) :=
  (∀ θ, Typed inv false Γ (expr P symbols)
    (encode P symbols (P.arrow (s.eval θ) (t.eval θ)))) ∧
  ∀ i, ∃ θ Δ, (pat P symbols i).Binds (encode P symbols (s.eval θ)) Δ

theorem domain {Γ : Env} {inv : Invariant} {s t : P.Term H}
    (live : LiveType P symbols Γ inv s t) : ∃ Q : X → P.Term H, s = P.tag Q := by
  have fitsAll (θ) := typed_fit P symbols _ _ Γ inv (live.1 θ)
  cases s with
  | hole y =>
    obtain ⟨v,avoids⟩ := P.alphabet.avoid .tag
    obtain ⟨_,eq⟩ := fitsAll (fun _ => v)
    exact (avoids _ eq).elim
  | node f args =>
    obtain ⟨_,eq⟩ := fitsAll (fun _ => P.R)
    have head := (Tree.node.inj eq).1
    subst f
    refine ⟨fun x => args (P.xs.key x),?_⟩
    rw [Program.tag]
    congr 1; funext i
    rw [P.xs.key_at]

variable {P} {D C : Bool → Constraint r X} (A : Compiles P D C)
    (Γ : Env) (inv : Invariant) (Q : X → P.Term H) (t : P.Term H)

include A

/-- Pointwise version of the translation. The result need only be R
    on index tuples that open at least one constructor. -/
theorem exact_type :
    LiveType P symbols Γ inv (P.tag Q) t ↔
    Answers (P.embed D) (P.embed C) (inst Q) ∧
    ∀ θ i, Holds (P.embed D i) (fun x => (Q x).eval θ) → t.eval θ = P.R := by
  unfold LiveType
  simp only [Program.tag_eval,typed_iff,binds]
  constructor
  · rintro ⟨checks,witnesses⟩
    constructor
    · intro i
      constructor
      · obtain ⟨θ,_,b,eq,_⟩ := witnesses i
        exact ⟨_,⟨θ,fun _ => rfl⟩,(A.guard _ _).mpr ⟨b,eq.symm⟩⟩
      · rintro g ⟨θ,eq⟩ pre
        obtain ⟨b,eb⟩ := (A.guard i g).mp pre
        rw [← eb]
        exact (A.use i b).mpr (checks θ i b ((funext eq).symm.trans eb.symm)).2
    · intro θ i pre
      obtain ⟨b,eb⟩ := (A.guard i _).mp pre
      exact (checks θ i b eb.symm).1
  · rintro ⟨answer,ret⟩
    constructor
    · intro θ i b matchEq
      have pre := (A.guard i _).mpr ⟨b,matchEq.symm⟩
      have ok := (answer i).2 _ ⟨θ,fun _ => rfl⟩ pre
      rw [matchEq] at ok
      exact ⟨ret θ i pre,(A.use i b).mp ok⟩
    · intro i
      obtain ⟨g,⟨θ,e⟩,d⟩ := (answer i).1
      obtain ⟨b,eq⟩ := (A.guard _ _).mp d
      exact ⟨θ,_,b,(funext e).symm.trans eq.symm,rfl⟩

theorem fixed_result :
    LiveType P symbols Γ inv (P.tag Q) P.result ↔ Answers (P.embed D) (P.embed C) (inst Q) := by
  rw [exact_type symbols A]
  simp

end
end JCA.Programs.Core
