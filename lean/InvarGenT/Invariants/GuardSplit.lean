import InvarGenT.Invariants.Scope

/- Each scheme has an inhabitation obligation. A guard conjunct that
   mentions no generalized parameter is already true at the chosen
   witnesses once that obligation succeeds. Only a conjunct mixing a
   generalized parameter and a witness can then restrict which parameter
   assignments are admitted, as witnesses change. -/
namespace InvarGenT.Invariants.Scope

def separate (C : Scope) (s : Spec) : Bool :=
  s.guard.all fun p =>
    (C.inside s).clear p.fv || p.fv.all (fun x => decide (x ∉ s.params))

def filtered (C : Scope) (s : Spec) : Bool :=
  C.allow s && C.separate s

theorem separate_iff (C : Scope) (s : Spec) :
    C.separate s = true ↔ ∀ p ∈ s.guard,
      (∀ x ∈ p.fv, x ∉ (C.inside s).witnesses) ∨ (∀ x ∈ p.fv, x ∉ s.params) := by
  simp only [separate, List.all_eq_true, Bool.or_eq_true, clear_iff, decide_eq_true_eq]

variable {C : Scope} {s : Spec} {ρ τ w z u j : Val}

theorem guardAware_filtered (ok : C.guardAware s = true) : C.filtered s = true := by
  refine Bool.and_eq_true_iff.mpr ⟨guardAware_allow ok, (separate_iff ..).mpr ?_⟩
  intro p hp
  exact Or.inl fun x hx => (clear_iff ..).mp ok x
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hp,hx⟩))

theorem filtered_allow (ok : C.filtered s = true) : C.allow s = true :=
  (Bool.and_eq_true_iff.mp ok).1

/-- Keep the old generalized arguments u while taking the witnesses from
    the second instance. The second arguments j need not agree with u. -/
theorem exchange (ok : C.separate s = true) (h : C.Varies ρ τ)
    (old : s.admits (C.enter s ρ w u)) (new : s.admits (C.enter s τ z j)) :
    s.admits (C.enter s τ z u) := by
  intro p hp
  rcases (separate_iff ..).mp ok p hp with stable | fixed
  · exact (p.stable (fun x hx =>
      h.inside s w z u x (stable x hx))).mp (old p hp)
  · have same : Agree (C.enter s τ z j) (C.enter s τ z u) p.fv := by
      intro x hx
      simp only [enter, replace, if_neg (fixed x hx)]
    exact (p.stable same).mp (new p hp)

/-- The two schemes need only be inhabited. They need not admit the
    same arguments at uninhabited choices of their free witnesses. -/
theorem equal_inhabited (ok : C.filtered s = true) (h : C.Varies ρ τ)
    (old : s.admits (C.enter s ρ w u)) (new : s.admits (C.enter s τ z j)) :
    s.instances (C.bind s ρ w) = s.instances (C.bind s τ z) := by
  have ty := filtered_allow ok
  have guard := (Bool.and_eq_true_iff.mp ok).2
  funext t
  apply propext
  constructor
  · rintro ⟨a,instanceOk,rfl⟩
    exact ⟨a, exchange guard h instanceOk new, stable_type ty h w z a⟩
  · rintro ⟨a,instanceOk,rfl⟩
    have reverse : C.Varies τ ρ := fun x absent => (h x absent).symm
    exact ⟨a, exchange guard reverse instanceOk old, (stable_type ty h w z a).symm⟩

end InvarGenT.Invariants.Scope
