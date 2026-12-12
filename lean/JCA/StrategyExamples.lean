import JCA.Strategy

namespace JCA.Controls
open Pattern

def rank (s : Bool) := if s then 2 else 0
abbrev T := Tree rank
def a : T := .node false (fun i => nomatch i)
def A : Alphabet rank := ⟨a,false,true,by decide⟩
def f (v : T) : T := .node true fun i => if i.val = 0 then v else a

def D (v : Fin 3) : Constraint rank (Fin 3) :=
  [⟨hole 0,node true fun i => if i.val = 0 then hole v else lift a⟩]
def C (y v : Fin 3) : Constraint rank (Fin 3) := [⟨hole y,hole v⟩]

theorem pre (θ : Fin 3 → T) (v : Fin 3) : Holds (D v) θ ↔ θ 0 = f (θ v) := by
  simp [Holds,D,eval,f,apply_ite (eval θ)]

theorem post (θ : Fin 3 → T) (y v : Fin 3) : Holds (C y v) θ ↔ θ y = θ v := by
  simp [Holds,C,eval]

/-- With both u and v available, return v. -/
theorem copy :
    HasPrefixAnswer (fun i => i ≠ 2) (fun _ : Unit => D 1) (fun _ => C 2 1) := by
  apply (term_strategy _ A _ _).mpr
  let B : Fin 3 → Pattern rank (Fin 3) := fun i => if i = 2 then hole 1 else hole i
  refine ⟨B,⟨fun _ h => if_neg h,?_⟩,(checks_iff A _ _ _).mpr ⟨?_,?_⟩⟩
  · intro j h i occ
    have : j = 2 := by omega
    subst j
    have : i = 1 := occ
    subst i
    decide
  · let θ : Fin 3 → T := fun i => if i = 0 then f a else a
    exact ⟨_,⟨θ,fun _ => rfl⟩,(pre _ 1).mpr rfl⟩
  · rintro g ⟨_,eq⟩ _
    apply (post _ _ _).mpr
    exact (eq 2).trans (eq 1).symm

/-- With only u available no term can project v from f(v,a). -/
theorem cannot_project :
    ¬ HasPrefixAnswer (fun i => i ≠ 1) (fun _ : Unit => D 2) (fun _ => C 1 2) := by
  intro h
  obtain ⟨B,s,check⟩ := (term_strategy _ A _ _).mp h
  let θ := fun (v : T) (i : Fin 3) => if i = 0 then f v else v
  have must (v : T) : (B 1).eval (θ v) = v := by
    let g := fun i => (B i).eval (θ v)
    have u : g 0 = f v := by unfold g; rw [s.1 0 (by decide)]; rfl
    have w : g 2 = v := by unfold g; rw [s.1 2 (by decide)]; rfl
    have ok : Holds (D 2) g := (pre _ _).mpr (by rw [u,w])
    have c := ((checks_iff A _ _ _).mp check).2 g ⟨θ v,fun _ => rfl⟩ ok
    exact ((post _ _ _).mp c).trans w
  cases eq : B 1 with
  | hole i =>
    have lt := (s.2 1 (by decide) i (by rw [eq]; exact rfl)).2
    have : i = 0 := by omega
    have bad := must a
    rw [eq,this] at bad
    exact Bool.noConfusion (Tree.node.inj (show f a = a from bad)).1
  | node g args =>
    obtain ⟨t,ne⟩ := A.avoid g
    have bad := must t
    rw [eq] at bad
    exact ne _ bad.symm

def two (row : Bool) : Constraint rank (Fin 1) :=
  [⟨hole 0,lift (if row then f a else a)⟩]

/-- Two compatible relevance tests need not admit a common witness. -/
theorem no_shared_specialization :
    HasPrefixAnswer (fun _ => False) two two ∧
    ¬ ∃ B, Strategy (rank := rank) (fun _ : Fin 1 => False) B ∧
      ∀ row, Checks (two row) (two row) B := by
  constructor
  · refine ⟨Empty,[],?_,?_⟩
    · intro _
      exact ⟨fun _ _ => a,⟨fun _ _ h => h.elim,fun _ _ _ _ _ => rfl⟩,fun _ _ h => by cases h⟩
    · intro row
      refine ⟨⟨fun _ => if row then f a else a,⟨Empty.elim,?_⟩,?_⟩,fun _ _ h => h⟩
      · intro _ h; cases h
      · simp [Holds,two,eval]
  · rintro ⟨B,scope,all⟩
    have eq (b : Bool) : (B 0).eval (fun _ => a) = if b then f a else a := by
      obtain ⟨g,⟨θ,inst⟩,h⟩ := ((checks_iff A _ _ _).mp (all b)).1
      have same : (B 0).eval (fun _ => a) = (B 0).eval θ :=
        congr_eval _ fun i occ => ((scope.2 0 (by simp) i occ).1).elim
      simp [Holds,two,eval] at h
      exact same.trans ((inst 0).symm.trans h)
    exact Bool.noConfusion (Tree.node.inj (show f a = a from (eq true).symm.trans (eq false))).1

end JCA.Controls
