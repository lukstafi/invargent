import JCA.Thesis.Search

/- Derive the required positive probes from the ordinary syntactic
   coverage contract. No designated names occur in the generated calls. -/
namespace JCA.Thesis

variable {S K I : Type} {F : Signature S K} {L : Language S} {V : S → Type} {s : S}

namespace Query

def extend (q : Query L s) (n : Nat) (t : S) := q.names t ⊕ Fin n

/-- Number the private names from 0. All replacement terms are evaluated
    on the same original assignment. A component may restrict those terms
    to public names, since the converse below uses no private names. -/
structure Proposal (q : Query L s) where
  n : Nat
  body : Pure L (q.extend n) s
  witnesses : Fin n → Expr L (q.extend n) s

variable {q : Query L s} (M : Model L V) (a : Proposal q)

def Proposal.Holds (r : q.names s → V s) (b : Fin a.n → V s) :=
  a.body.Holds M (Sum.elim r b)

structure Proposal.Sound : Prop where
  valid : ∀ old : Fin a.n → V s, q.q.Wins (fun r =>
    a.Holds M r (fun i => (a.witnesses i).eval M (Sum.elim r old)))
  consistent : ∃ r b, q.premise.Holds M r ∧ a.Holds M r b
  relevant : ∀ r b, q.premise.Holds M r → a.Holds M r b → q.conclusion.Holds M r

/-- Definition 4.4 compares answers using one tuple of terms. -/
def Proposal.Covers (target : Proposal q) :=
  ∃ θ : Fin a.n → Expr L (q.extend target.n) s,
    ∀ r b, target.Holds M r b →
      a.Holds M r (fun i => (θ i).eval M (Sum.elim r b))

theorem Proposal.Sound.positive (init : V s) (h : a.Sound M) : q.Positive M := by
  obtain ⟨r,b,guard,ok⟩ := h.consistent
  refine ⟨fun z => ∃ u, a.Holds M z u,?_,⟨r,guard,b,ok⟩,?_⟩
  · exact (h.valid (fun _ => init)).mono (fun _ yes => ⟨_,yes⟩)
  · rintro z ⟨hz,u,hu⟩
    exact h.relevant z u hz hu

def publicOnly (q : Query L s) (A : Pure L q.names s) : Proposal q :=
  ⟨0,A.map (Atom.subst (fun x => .var (.inl x))),fun i => nomatch i⟩

theorem publicOnly_iff {A : Pure L q.names s} {r : q.names s → V s} {b} :
    (q.publicOnly A).Holds M r b ↔ A.Holds M r :=
  Pure.holds_subst M

/-- The two permitted shapes make it possible to turn any semantic
    witness into a written conjunction. The arbitrary universal assignment
    below is itself a legal play of an all-universal prefix. -/
theorem Positive.written (init : V s) (h : q.Positive M) : ∃ a : Proposal q, a.Sound M := by
  obtain ⟨R,win,⟨r,guard,ok⟩,rel⟩ := h
  rcases q.shape with empty | all
  · have top (z : q.names s → V s) : q.premise.Holds M z := by
      rw [empty]; simp [Pure.Holds]
    refine ⟨q.publicOnly q.conclusion,⟨?_,?_,?_⟩⟩
    · intro old
      exact win.mono (fun z hz => (publicOnly_iff M).mpr (rel z ⟨top z,hz⟩))
    · exact ⟨r,fun _ => init,guard,(publicOnly_iff M).mpr (rel r ⟨guard,ok⟩)⟩
    · exact fun _ _ _ yes => (publicOnly_iff M).mp yes
  · obtain ⟨f,legal,real⟩ := win
    have trivialBody (z : q.names s → V s) (b) : (q.publicOnly []).Holds M z b :=
      (publicOnly_iff M).mpr (by simp [Pure.Holds])
    refine ⟨q.publicOnly [],⟨fun _ => ⟨f,legal,fun _ => trivialBody _ _⟩,
      ⟨r,fun _ => init,guard,trivialBody _ _⟩,?_⟩⟩
    intro z _ hz _
    have eq : f z = z := funext (fun i => legal.copy z i (all i))
    exact rel z ⟨hz,eq ▸ real z⟩

end Query

abbrev Stream (L : Language S) := (s : S) → (q : Query L s) → Nat → List q.Proposal

namespace Stream

variable (e : Stream L)

structure Correct (M : Model L V) : Prop where
  sound : ∀ s q n a, a ∈ e s q n → a.Sound M
  complete : ∀ s q (a : Query.Proposal (s := s) q), a.Sound M →
    ∃ n b, b ∈ e s q n ∧ b.Covers M a

def probe : Probe L := fun s q n => !(e s q n).isEmpty

theorem probe_exact {M : Model L V} (init : ∀ s, V s) (ok : e.Correct M) :
    e.probe.Exact M := by
  intro s q
  constructor
  · rintro ⟨n,h⟩
    cases eq : e s q n with
    | nil => simp [probe,eq] at h
    | cons a _ =>
      exact Query.Proposal.Sound.positive M a (init s)
        (ok.sound s q n a (by simp [eq]))
  · intro h
    obtain ⟨a,ha⟩ := Query.Positive.written M (init s) h
    obtain ⟨n,b,mem,_⟩ := ok.complete s q a ha
    refine ⟨n,?_⟩
    cases eq : e s q n with
    | nil => rw [eq] at mem; contradiction
    | cons => simp [probe,eq]

end Stream

/-- Theorem 4.5R for constructors with two possible roots. Given a
    covering source of well-sorted syntax and a sound and complete
    enumerator for each side sort, the exhaustive stream emits precisely
    the admissible mixed answers. Each stage is a finite computation. -/
theorem combination [DecidableEq S] [DecidableEq K]
    (jobs : I → Context F L) (e : Stream L) (source : Nat → List (Search.Guess jobs))
    {M : Model L V} (many : Ty.Diverse F V) (init : ∀ s, V s)
    (components : e.Correct M) (covers : ∀ g, ∃ k, g ∈ source k)
    (a : Search.Written jobs) :
    (∃ n, a ∈ Search.stage jobs (Engine.general F L) e.probe source n) ↔ Search.Answer jobs M a :=
  Search.exhaustive jobs _ e.probe source (Engine.general_correct many init)
    (e.probe_exact init components) covers a

/-- The same enumeration theorem for the product case, including a
    single constant with no side arguments. -/
theorem combination_flat [DecidableEq S] (d : Flat F)
    (jobs : I → Context F L) (e : Stream L) (source : Nat → List (Search.Guess jobs))
    {M : Model L V} (init : ∀ s, V s) (components : e.Correct M)
    (covers : ∀ g, ∃ k, g ∈ source k) (a : Search.Written jobs) :
    (∃ n, a ∈ Search.stage jobs (d.engine L) e.probe source n) ↔ Search.Answer jobs M a :=
  Search.exhaustive jobs _ e.probe source (d.engine_correct M init)
    (e.probe_exact init components) covers a

end JCA.Thesis
