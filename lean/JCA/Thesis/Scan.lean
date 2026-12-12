import JCA.Thesis.Equations

namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {E V : S → Type}

/-- Descending through equal heads exposes either a clash, a type
    binding forced by the equations, or a list of side equalities. -/
inductive Scan (F : Signature S K) (E : S → Type) (X : Type) where
  | clash
  | bind (x : X) (t : Term F E X)
  | agree (g : Guards E)

namespace Scan

abbrev Goal (F : Signature S K) (E V : S → Type) (X : Type) :=
  Family E V → (X → Ty F V) → Prop

def Correct (active : X → Prop) (P : Goal F E V X) : Scan F E X → Prop
  | .clash => ∀ ρ θ, ¬ P ρ θ
  | .bind x t => active x ∧ t.Uses active ∧ ¬ t.Occurs x ∧
      ∀ ρ θ, P ρ θ → θ x = t.eval ρ θ
  | .agree g => ∀ ρ θ, P ρ θ ↔ g.Holds ρ

variable {active : X → Prop} {P Q : Goal F E V X} {a b : Scan F E X}

theorem Correct.congr (h : a.Correct active P) (same : ∀ ρ θ, P ρ θ ↔ Q ρ θ) :
    a.Correct active Q := by
  cases a with
  | clash => exact fun ρ θ hq => h ρ θ ((same ρ θ).mpr hq)
  | bind x t =>
    obtain ⟨hx,ht,free,force⟩ := h
    exact ⟨hx,ht,free,fun ρ θ hq => force ρ θ ((same ρ θ).mpr hq)⟩
  | agree => exact fun ρ θ => (same ρ θ).symm.trans (h ρ θ)

def merge : Scan F E X → Scan F E X → Scan F E X
  | .agree g,.agree h => .agree (g ++ h)
  | .agree _,y => y
  | x,_ => x

theorem Correct.merge (h : a.Correct active P) (k : b.Correct active Q) :
    (a.merge b).Correct active (fun ρ θ => P ρ θ ∧ Q ρ θ) := by
  cases a with
  | clash => exact fun ρ θ w => h ρ θ w.1
  | bind =>
    obtain ⟨hx,ht,free,force⟩ := h
    exact ⟨hx,ht,free,fun ρ θ w => force ρ θ w.1⟩
  | agree =>
    cases b with
    | clash => exact fun ρ θ w => k ρ θ w.2
    | bind =>
      obtain ⟨hx,ht,free,force⟩ := k
      exact ⟨hx,ht,free,fun ρ θ w => force ρ θ w.2⟩
    | agree =>
      intro ρ θ
      change P ρ θ ∧ Q ρ θ ↔ Guards.Holds (_ ++ _) ρ
      rw [h ρ θ,k ρ θ,Guards.append]

def collect {I : Type} (f : I → Scan F E X) : List I → Scan F E X
  | [] => .agree []
  | i :: is => (f i).merge (collect f is)

theorem collect_correct {I : Type} {f : I → Scan F E X} {R : I → Goal F E V X}
    {xs : List I} (h : ∀ i ∈ xs, (f i).Correct active (R i)) :
    (collect f xs).Correct active (fun ρ θ => ∀ i ∈ xs, R i ρ θ) := by
  induction xs with
  | nil =>
    intro ρ θ
    change (∀ i ∈ ([] : List I), R i ρ θ) ↔ Guards.Holds [] ρ
    simp [Guards.Holds]
  | cons i xs ih =>
    refine ((h i (by simp)).merge (ih (fun j hj => h j (by simp [hj])))).congr ?_
    intro ρ θ
    simp

def side (k : K) (u v : (j : Fin (F.arity k)) → E (F.sort k j)) : Guards E :=
  List.ofFn fun j => ⟨F.sort k j, u j, v j⟩

theorem side_holds {k : K} {u v : (j : Fin (F.arity k)) → E (F.sort k j)}
    {ρ : Family E V} :
    (side (F := F) k u v).Holds ρ ↔
      (fun j => ρ _ (u j)) = (fun j => ρ _ (v j)) := by
  constructor
  · intro h
    funext j
    exact h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro eq i mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    exact congrFun eq j

variable [DecidableEq X]

def orient (x : X) (t : Term F E X) : Scan F E X :=
  if x ∈ t.names then .clash else .bind x t

def compare [DecidableEq K] : Term F E X → Term F E X → Scan F E X
  | .hole x,.hole y => if x = y then .agree [] else .bind x (.hole y)
  | .hole x,t@(.node ..) => orient x t
  | t@(.node ..),.hole x => orient x t
  | .node k u lhs,.node l v rhs =>
    if h : l = k then
      let w : (j : Fin (F.arity k)) → E (F.sort k j) := h ▸ v
      let rest : Fin (F.rank k) → Term F E X := h ▸ rhs
      merge (.agree (side (F := F) k u w))
        (collect (fun j => compare (lhs j) (rest j)) (List.ofFn id))
    else .clash

theorem orient_correct {x : X} {k : K} {idx} {args : Fin (F.rank k) → Term F E X}
    (hx : active x) (use : (Term.node k idx args).Uses active) :
    (orient x (.node k idx args)).Correct active
      (fun ρ (θ : X → Ty F V) => θ x = (Term.node k idx args).eval ρ θ) := by
  unfold orient
  split
  · rename_i mem
    exact Term.occurs_clash (Term.mem_names.mp mem)
  · rename_i miss
    exact ⟨hx,use,fun h => miss (Term.mem_names.mpr h),fun _ _ eq => eq⟩

end Scan
end JCA.Thesis

namespace JCA.Thesis
variable {S K X : Type} {F : Signature S K} {E V : S → Type}
   {active : X → Prop} [DecidableEq X] [DecidableEq K]

namespace Scan

theorem compare_correct {t u : Term F E X} (ht : t.Uses active) (hu : u.Uses active) :
    (compare t u).Correct active
      (fun ρ (θ : X → Ty F V) => t.eval ρ θ = u.eval ρ θ) := by
  induction t generalizing u with
  | hole x =>
    cases u with
    | hole y =>
      rw [compare]
      split
      · rename_i eq
        subst y
        simp [Correct,Term.eval,Guards.Holds]
      · rename_i ne
        exact ⟨ht x rfl,hu,ne,fun _ _ eq => eq⟩
    | node => exact orient_correct (ht x rfl) hu
  | node k idx args ih =>
    cases u with
    | hole x =>
      exact (orient_correct (V := V) (hu x rfl) ht).congr (fun _ _ => eq_comm)
    | node l idx' args' =>
      by_cases h : l = k
      · subst l
        rw [compare,dif_pos rfl]
        have a : Correct active (fun ρ (_ : X → Ty F V) =>
            (fun j => ρ _ (idx j)) = (fun j => ρ _ (idx' j)))
            (.agree (side (F := F) k idx idx')) :=
          fun _ _ => side_holds.symm
        have b := collect_correct
          (active := active)
          (f := fun j => compare (args j) (args' j))
          (R := fun j ρ (θ : X → Ty F V) => (args j).eval ρ θ = (args' j).eval ρ θ)
          (xs := List.ofFn id) (fun j _ => ih j (ht.child j) (hu.child j))
        refine (a.merge b).congr ?_
        intro ρ θ
        simp only [Term.eval,Ty.node.injEq,heq_eq_eq,true_and]
        constructor
        · rintro ⟨eq,all⟩
          exact ⟨eq,funext (fun j => all j (List.mem_ofFn.mpr ⟨j,rfl⟩))⟩
        · rintro ⟨eq,all⟩
          exact ⟨eq,fun j _ => congrFun all j⟩
      · rw [compare,dif_neg h]
        exact fun _ _ eq => h (Ty.node.inj eq).1.symm

end Scan

def Equations.scan (es : Equations F E X) : Scan F E X :=
  Scan.collect (fun e => Scan.compare e.1 e.2) es

theorem Equations.scan_correct {es : Equations F E X} (h : es.Uses active) :
    es.scan.Correct active (es.Holds (V := V)) :=
  Scan.collect_correct (R := fun e ρ θ => e.1.eval ρ θ = e.2.eval ρ θ)
    (fun e mem => Scan.compare_correct (h e mem).1 (h e mem).2)

end JCA.Thesis

namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {E V : S → Type}

namespace Scan

/-- In a conclusion the residual holes are rigid. Any nontrivial
    binding can be refuted while fixing all side values. -/
def rigid : Scan F E X → Option (Guards E)
  | .agree g => some g
  | _ => none

theorem Correct.rigid {active : X → Prop} {P : Goal F E V X} {a : Scan F E X}
    (h : a.Correct active P) (many : Ty.Diverse F V) (ρ : Family E V) :
    (∀ θ, P ρ θ) ↔ ∃ g, a.rigid = some g ∧ g.Holds ρ := by
  classical
  obtain ⟨v,w,ne⟩ := many
  cases a with
  | clash =>
    constructor
    · intro all; exact (h ρ (fun _ => v) (all _)).elim
    · rintro ⟨_,e,_⟩; contradiction
  | agree g =>
    constructor
    · intro all; exact ⟨g,rfl,(h ρ _).mp (all (fun _ => v))⟩
    · rintro ⟨_,eq,ok⟩ θ
      cases eq
      exact (h ρ θ).mpr ok
  | bind x t =>
    constructor
    · intro all
      let a := fun _ : X => v
      let b := fun y : X => if y = x then w else v
      have same : t.eval ρ a = t.eval ρ b := by
        refine Term.eval_congr ?_ (fun _ _ _ => rfl)
        intro y occ
        have miss : y ≠ x := by rintro rfl; exact h.2.2.1 occ
        simp [a,b,miss]
      have bad := (h.2.2.2 ρ a (all a)).trans (same.trans (h.2.2.2 ρ b (all b)).symm)
      exact (ne (congrArg Ty.root (show v = w by simpa [a,b] using bad))).elim
    · rintro ⟨_,eq,_⟩; contradiction

end Scan
end JCA.Thesis
