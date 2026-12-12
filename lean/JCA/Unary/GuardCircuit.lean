import JCA.Unary.GuardTest

namespace JCA.Unary.Guarded
open CNF Words.ThreeSAT
variable {A X B : Type}

def guard (W : Nat) (g : Words.Guard A X B) : Formula (Node A X B) :=
  testIf W (.flag g.cond.1,g.cond.2) (g.lhs,g.rhs)

def plain (W : Nat) (p : Expr A X × Expr A X) : Formula (Node A X B) :=
  testIf W (.arith (.fixed true),true) p

def build (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) : Formula (Node A X B) :=
  let W := width (total gs es)
  pin (.arith (.fixed false)) false ++ pin (.arith (.fixed true)) true ++
    cs.flatMap requireClause ++ gs.flatMap (guard W) ++ es.flatMap (plain W)

theorem built (u : Node A X B → Bool) (cs : Words.CNF B)
    (gs : GuardList A X B) (es : System A X) :
    Models u (build cs gs es) ↔ (∀ b, values u (.fixed b) = b) ∧
      Models u (cs.flatMap requireClause) ∧
      (∀ g ∈ gs, Models u (guard (width (total gs es)) g)) ∧
      ∀ p ∈ es, Models u (plain (width (total gs es)) p) := by
  simp only [build,combined,pinned]
  rw [each u (guard _) _,each u (plain _) _]
  constructor
  · rintro ⟨⟨⟨⟨f,t⟩,c⟩,g⟩,e⟩
    exact ⟨by rintro (_|_); exact f; exact t,c,g,e⟩
  · rintro ⟨bits,c,g,e⟩
    exact ⟨⟨⟨⟨bits _,bits _⟩,c⟩,g⟩,e⟩

def solution (gs : GuardList A X B) (es : System A X) (u : Node A X B → Bool) : X → List A :=
  instantiate (select (flags u) gs es) (recover (width (total gs es)) (values u))

theorem build_sound [Subsingleton A] {cs : Words.CNF B} {gs : GuardList A X B}
    {es : System A X} {u} (h : Models u (build cs gs es)) :
    Words.Guarded (solution gs es u) (flags u) cs gs es := by
  obtain ⟨bits,ok,guards,plainRows⟩ := (built ..).mp h
  apply (guarded_iff ..).mpr
  refine ⟨clauses_sound ok,instantiate_solves ?_⟩
  unfold Balanced
  rw [selected]
  have pos : 0 < width (total gs es) := Nat.succ_pos _
  exact ⟨fun g m => testIf_sound bits pos (guards g m),
    fun p m => testIf_sound bits pos (plainRows p m) (bits true)⟩

theorem build_complete {cs : Words.CNF B} {gs : GuardList A X B} {es : System A X}
    {v : B → Bool} {k : X → Nat} (ok : Words.Allowed v cs)
    (fits : ∀ x, k x < 2 ^ total gs es) (yes : Balanced (select v gs es) k) :
    Models (extend v k) (build cs gs es) := by
  unfold Balanced at yes
  rw [selected] at yes
  apply (built ..).mpr
  refine ⟨fun _ => rfl,clauses_complete k ok,fun g m => ?_,fun p m => ?_⟩
  · exact testIf_complete fits (guards_fit m es) (yes.1 g m)
  · exact testIf_complete fits (equations_fit m gs) (fun _ => yes.2 p m)

/-- Both translations preserve the values of every selector. -/
theorem fixed_flags [Subsingleton A] (cs : Words.CNF B)
    (gs : GuardList A X B) (es : System A X) (v : B → Bool) :
    (∃ u, flags u = v ∧ Models u (build cs gs es)) ↔
      ∃ σ, Words.Guarded σ v cs gs es := by
  constructor
  · rintro ⟨u,rfl,h⟩
    exact ⟨_,build_sound h⟩
  · rintro ⟨σ,h⟩
    obtain ⟨k,yes,fits⟩ := small h
    exact ⟨extend v k,rfl,build_complete h.1 fits yes⟩

theorem build_iff [Subsingleton A] (cs : Words.CNF B)
    (gs : GuardList A X B) (es : System A X) :
    Words.ThreeSAT.Sat (build cs gs es) ↔ ∃ σ v, Words.Guarded σ v cs gs es := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_,_,build_sound h⟩
  · rintro ⟨σ,v,h⟩
    obtain ⟨u,_,ok⟩ := (fixed_flags _ _ _ v).mpr ⟨σ,h⟩
    exact ⟨u,ok⟩

end JCA.Unary.Guarded
