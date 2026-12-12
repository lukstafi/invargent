import JCA.Thesis.Syntax

namespace JCA.Thesis
variable {S K X H : Type} {F : Signature S K} {E V W : S → Type}

abbrev Equations (F : Signature S K) (E : S → Type) (X : Type) :=
  List (Term F E X × Term F E X)
abbrev Guards (E : S → Type) := List ((s : S) × E s × E s)

def Guards.Holds (g : Guards E) (ρ : Family E V) :=
  ∀ i ∈ g, ρ i.1 i.2.1 = ρ i.1 i.2.2

def Guards.At (g : Guards E) (s : S) (ρ : E s → V s) :=
  ∀ a b, (⟨s,a,b⟩ : (s : S) × E s × E s) ∈ g → ρ a = ρ b

theorem Guards.holds_iff {g : Guards E} {ρ : Family E V} :
    g.Holds ρ ↔ ∀ s, g.At s (ρ s) := by
  constructor
  · exact fun h s a b mem => h ⟨s,a,b⟩ mem
  · rintro h ⟨s,a,b⟩ mem; exact h s a b mem

@[simp] theorem Guards.append {g h : Guards E} {ρ : Family E V} :
    Guards.Holds (g ++ h) ρ ↔ g.Holds ρ ∧ h.Holds ρ := by
  simp only [Holds,List.mem_append]
  exact ⟨fun f => ⟨fun i m => f i (.inl m),fun i m => f i (.inr m)⟩,
    fun z i m => m.elim (z.1 i) (z.2 i)⟩

def Ty.nodes : Ty F V → Nat
  | .node _ _ args => (List.ofFn fun i => nodes (args i)).sum + 1

private theorem le_sum {x : Nat} {xs : List Nat} (mem : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h; omega

theorem Ty.smaller {k : K} {idx} {args : Fin (F.rank k) → Ty F V}
    (i : Fin (F.rank k)) : (args i).nodes < (Ty.node k idx args).nodes :=
  Nat.lt_succ_of_le (le_sum (List.mem_ofFn.mpr ⟨i,rfl⟩))

namespace Term

def names : Term F E X → List X
  | .hole x => [x]
  | .node _ _ args => (List.ofFn fun i => names (args i)).flatten

theorem mem_names {x : X} {t : Term F E X} : x ∈ t.names ↔ t.Occurs x := by
  induction t with
  | hole => simp [names,Occurs]
  | node k idx args ih =>
    rw [names,List.mem_flatten,Occurs]
    constructor
    · rintro ⟨_,mem,h⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact ⟨i,(ih i).mp h⟩
    · rintro ⟨i,h⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,(ih i).mpr h⟩

theorem occurs_size {x : X} {t : Term F E X} (occ : t.Occurs x)
    (ρ : Family E V) (θ : X → Ty F V) : (θ x).nodes ≤ (t.eval ρ θ).nodes := by
  induction t with
  | hole y => cases (show x = y from occ); exact Nat.le_refl _
  | node k idx args ih =>
    obtain ⟨i,h⟩ := occ
    apply Nat.le_trans (ih i h)
    exact Nat.le_of_lt (Ty.smaller (args := fun j => (args j).eval ρ θ) i)

theorem occurs_clash {x : X} {k : K} {idx} {args : Fin (F.rank k) → Term F E X}
    (occ : (node k idx args).Occurs x) (ρ : Family E V) (θ : X → Ty F V) :
    θ x ≠ (node k idx args).eval ρ θ := by
  rintro eq
  obtain ⟨i,h⟩ := occ
  have less : (θ x).nodes < ((node k idx args).eval ρ θ).nodes :=
    Nat.lt_of_le_of_lt (occurs_size h ρ θ)
      (Ty.smaller (args := fun j => (args j).eval ρ θ) i)
  rw [eq] at less
  exact Nat.lt_irrefl _ less

def Uses (active : X → Prop) (t : Term F E X) := ∀ x, t.Occurs x → active x

theorem Uses.child {active : X → Prop} {k : K} {idx} {args : Fin (F.rank k) → Term F E X}
    (h : (node k idx args).Uses active) (i) : (args i).Uses active :=
  fun x occ => h x ⟨i,occ⟩

theorem Uses.subst {active : X → Prop} {next : H → Prop} {τ : X → Term F E H}
    {t : Term F E X} (h : t.Uses active) (cover : ∀ x, active x → (τ x).Uses next) :
    (t.subst (fun _ => id) τ).Uses next := by
  induction t with
  | hole x => exact cover x (h x rfl)
  | node k idx args ih =>
    rintro x ⟨i,occ⟩
    exact ih i (h.child i) x occ

end Term

namespace Equations

def Holds (es : Equations F E X) (ρ : Family E V) (θ : X → Ty F V) :=
  ∀ e ∈ es, e.1.eval ρ θ = e.2.eval ρ θ

def names (es : Equations F E X) := es.flatMap (fun e => e.1.names ++ e.2.names)

def Uses (active : X → Prop) (es : Equations F E X) :=
  ∀ e ∈ es, e.1.Uses active ∧ e.2.Uses active

theorem covered (es : Equations F E X) : es.Uses (fun x => x ∈ es.names) := by
  intro e mem
  exact ⟨fun x occ => List.mem_flatMap.mpr
    ⟨e,mem,List.mem_append.mpr (Or.inl (Term.mem_names.mpr occ))⟩,
    fun x occ => List.mem_flatMap.mpr
    ⟨e,mem,List.mem_append.mpr (Or.inr (Term.mem_names.mpr occ))⟩⟩

def subst (es : Equations F E X) (σ : Family E W) (τ : X → Term F W H) :
    Equations F W H := es.map fun e => (e.1.subst σ τ,e.2.subst σ τ)

theorem Uses.subst {es : Equations F E X} {active : X → Prop} {next : H → Prop}
    {τ : X → Term F E H} (h : es.Uses active)
    (cover : ∀ x, active x → (τ x).Uses next) :
    (es.subst (fun _ => id) τ).Uses next := by
  intro e mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact ⟨(h x hx).1.subst cover,(h x hx).2.subst cover⟩

theorem holds_subst {es : Equations F E X} {σ : Family E W} {τ : X → Term F W H}
    {ρ : Family W V} {θ : H → Ty F V} :
    (es.subst σ τ).Holds ρ θ ↔
      es.Holds (fun s e => ρ s (σ s e)) (fun x => (τ x).eval ρ θ) := by
  simp only [Holds,subst,List.forall_mem_map,Term.eval_subst]

end Equations
end JCA.Thesis
