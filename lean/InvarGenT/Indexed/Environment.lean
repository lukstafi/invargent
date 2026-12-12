import InvarGenT.Indexed.Types

namespace InvarGenT.Indexed
open Symbolic SortModel

def mentioned (ps : List Atom) := ps.flatMap Test.reads

def update (xs : List Name) (ρ τ : Val) : Val := write (L := integers.language) xs ρ τ

theorem terms_agree (ps : List Atom) {ρ τ : Val} (h : ∀ x ∈ mentioned ps, ρ x = τ x) :
    allHold ρ ps ↔ allHold τ ps := agree_atoms (L := integers.language) () (as := ps) h

structure Schema where
  guard : List Atom
  type : TypeExpr

namespace Schema

def denotes (s : Schema) : Scheme :=
  fun t => ∃ ρ, allHold ρ s.guard ∧ s.type.eval ρ = t

def names (s : Schema) := mentioned s.guard ++ s.type.reads

theorem covers (s : Schema) (ρ τ : Val) :
    (allHold (update s.names ρ τ) s.guard ↔ allHold τ s.guard) ∧
      s.type.eval (update s.names ρ τ) = s.type.eval τ := by
  refine ⟨terms_agree _ ?_,TypeExpr.agree _ ?_⟩
  · exact fun _ h => write_in _ _ (List.mem_append_left _ h)
  · exact fun _ h => write_in _ _ (List.mem_append_right _ h)

end Schema

abbrev Globals := List (Name × Schema)
abbrev Locals := List (Name × TypeExpr)

def global (G : Globals) : Env := fun x =>
  match G.lookup x with
  | some s => s.denotes
  | none => fun _ => False

def ground (ρ : Val) (Γ : Locals) : Bindings := Γ.map fun (x,t) => (x,t.eval ρ)
def env (G : Globals) (ρ : Val) (Γ : Locals) := (global G).extend (ground ρ Γ)

theorem global_cons (G : Globals) (x : Name) (s : Schema) :
    global ((x,s)::G) = (global G).push x s.denotes := by
  funext y
  by_cases h : y = x
  · subst y; simp [global,Env.push]
  · simp [global,Env.push,h,beq_eq_false_iff_ne.mpr h,List.lookup]

theorem lookup_ground (Γ : Locals) (ρ : Val) (x : Name) :
    (ground ρ Γ).lookup x = (Γ.lookup x).map (TypeExpr.eval ρ) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    obtain ⟨y,t⟩ := a
    unfold ground at *
    cases e : x == y <;> simp [List.lookup,e,ih]

theorem extend_ground (G : Globals) (Γ Δ : Locals) (ρ : Val) :
    env G ρ (Δ ++ Γ) = (env G ρ Γ).extend (ground ρ Δ) := by
  funext x t
  unfold env Env.extend
  have eq : ground ρ (Δ ++ Γ) = ground ρ Δ ++ ground ρ Γ := List.map_append
  rw [eq,List.lookup_append]
  cases (ground ρ Δ).lookup x <;> rfl

def localNames (Γ : Locals) := Γ.flatMap fun e => e.2.reads

theorem ground_agree (Γ : Locals) {ρ τ : Val}
    (h : ∀ x ∈ localNames Γ, ρ x = τ x) : ground ρ Γ = ground τ Γ := by
  unfold ground
  apply List.map_congr_left
  rintro ⟨x,t⟩ m
  exact congrArg (Prod.mk x) (t.agree (fun _ hm => h _ (List.mem_flatMap.mpr ⟨_,m,hm⟩)))

/-- Locals have one type. A reference to a global supplies an instance
    of its closed scheme. -/
def reference (G : Globals) (Γ : Locals) (x : Name) (args : Instance) (t : TypeExpr) : F :=
  match Γ.lookup x with
  | some u => u.equal t
  | none =>
    match G.lookup x with
    | none => impossible
    | some s => .and (tests (s.guard.map (changeTest args))) ((s.type.apply args).equal t)

theorem reference_ok {G : Globals} {Γ : Locals} {x : Name} {args : Instance}
    {t : TypeExpr} {ρ : Val} (ok : valid ρ (reference G Γ x args t)) :
    env G ρ Γ x (t.eval ρ) := by
  unfold env Env.extend
  rw [lookup_ground]
  unfold reference at ok
  cases l : Γ.lookup x with
  | some u =>
    rw [l] at ok
    exact ((u.equal_iff t ρ).mp ok).symm
  | none =>
    rw [l] at ok
    change global G x (t.eval ρ)
    unfold global
    cases e : G.lookup x with
    | none => rw [e] at ok; exact (absurdity ρ ok).elim
    | some s =>
      rw [e] at ok
      refine ⟨point ρ args,(change_all ..).mp ((tests_iff ..).mp ok.1),?_⟩
      rw [← TypeExpr.apply_eval]
      exact (TypeExpr.equal_iff ..).mp ok.2

end InvarGenT.Indexed
