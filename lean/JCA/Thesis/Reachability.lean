import Std

/- A source case may have several normalized guards. Relevance is a
   conjunction across the alternatives. A requested source witness can
   be supplied by any one of them, with its own local variables. -/
namespace JCA.Thesis.Reachability

inductive Policy where
  | strict
  | conditional
  | exempt

def Policy.requires : Policy → Prop → Prop
  | .strict,_ => True
  | .conditional,feasible => feasible
  | .exempt,_ => False

variable {R I : Type} {W : I → Type} (p : Policy) (D C A : R → Prop)
    (G H : (i : I) → R → W i → Prop)

def Source :=
  (∀ r, D r → A r → C r) ∧ (p.requires (∃ r, D r) → ∃ r, D r ∧ A r)

def Expanded :=
  (∀ i r w, G i r w → A r → H i r w) ∧
    (p.requires (∃ i r w, G i r w) → ∃ i r w, G i r w ∧ A r)

theorem normalize (cover : ∀ r, D r ↔ ∃ i w, G i r w)
    (preserve : ∀ i r w, G i r w → (C r ↔ H i r w)) :
    Source p D C A ↔ Expanded p A G H := by
  have sat : (∃ r, D r) ↔ ∃ i r w, G i r w := by
    constructor
    · rintro ⟨r,d⟩
      obtain ⟨i,w,g⟩ := (cover r).mp d
      exact ⟨i,r,w,g⟩
    · rintro ⟨i,r,w,g⟩; exact ⟨r,(cover r).mpr ⟨i,w,g⟩⟩
  rw [Source,Expanded,sat]
  constructor
  · rintro ⟨rel,active⟩
    refine ⟨fun i r w g a => (preserve i r w g).mp
      (rel r ((cover r).mpr ⟨i,w,g⟩) a),?_⟩
    intro need
    obtain ⟨r,d,a⟩ := active need
    obtain ⟨i,w,g⟩ := (cover r).mp d
    exact ⟨i,r,w,g,a⟩
  · rintro ⟨rel,active⟩
    constructor
    · intro r d a
      obtain ⟨i,w,g⟩ := (cover r).mp d
      exact (preserve i r w g).mpr (rel i r w g a)
    · intro need
      obtain ⟨i,r,w,g,a⟩ := active need
      exact ⟨r,(cover r).mpr ⟨i,w,g⟩,a⟩

theorem negative :
    Source p D (fun _ => False) A ↔
      (¬ ∃ r, D r ∧ A r) ∧ ¬ p.requires (∃ r, D r) := by
  constructor
  · rintro ⟨h,active⟩
    have no : ¬ ∃ r, D r ∧ A r := fun ⟨r,d,a⟩ => h r d a
    exact ⟨no,fun req => no (active req)⟩
  · exact fun h => ⟨fun r d a => h.1 ⟨r,d,a⟩,fun req => (h.2 req).elim⟩

/-- If a negative guard forces some positive guards, adding their
    conclusions does not change exclusion under the same answer. -/
theorem enrich (premise conclusion : I → R → Prop)
    (forces : ∀ r, D r → ∀ i, premise i r)
    (relevant : ∀ i r, premise i r → A r → conclusion i r) :
    (∃ r, D r ∧ A r) ↔ ∃ r, D r ∧ A r ∧ ∀ i, conclusion i r :=
  ⟨fun ⟨r,d,a⟩ => ⟨r,d,a,fun i => relevant i r (forces r d i) a⟩,
   fun ⟨r,d,a,_⟩ => ⟨r,d,a⟩⟩

theorem split_counterexample :
    Source .strict (fun b : Bool => b = false ∨ b = true) (fun _ => True) (· = false) ∧
      ¬ Source .strict (· = true) (fun _ => True) (· = false) := by
  refine ⟨⟨fun _ _ _ => trivial,fun _ => ⟨false,.inl rfl,rfl⟩⟩,?_⟩
  intro h
  obtain ⟨_,rfl,e⟩ := h.2 trivial
  contradiction

theorem policy_counterexample :
    Source .exempt (· = (0 : Nat)) (fun _ => False) (· = 1) ∧
      ¬ Source .conditional (· = (0 : Nat)) (fun _ => False) (· = 1) := by
  simp [negative,Policy.requires]

end JCA.Thesis.Reachability
