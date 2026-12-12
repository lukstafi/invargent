import InvarGenT.Rational.Elementarity
import InvarGenT.Rational.Atoms

namespace InvarGenT.Rational
variable {S : Signature} {Γ : Type} {A : Axis} {n : Nat}

/-- A tag may include evaluated integer indices and other discrete fields.
    Its number of rational and recursive arguments is fixed. -/
structure Head (S : Signature) (Γ : Type) where
  tag : Γ → S.Tag
  width : Nat
  arity : Nat
  fields : ∀ σ, S.fields (tag σ) = width
  args : ∀ σ, S.args (tag σ) = arity

namespace Head

def fixed (S : Signature) (Γ : Type) (k : S.Tag) : Head S Γ :=
  ⟨fun _ => k,S.fields k,S.args k,fun _ => rfl,fun _ => rfl⟩

def form (h : Head S Γ) (σ : Γ) (v : Fin h.width → A.V)
    (ts : Fin h.arity → Tree S A) : Tree S A :=
  .node (h.tag σ) (fun i => v (i.cast (h.fields σ))) (fun i => ts (i.cast (h.args σ)))

theorem form_iff (h : Head S Γ) (σ : Γ) (v : Fin h.width → A.V)
    (ts : Fin h.arity → Tree S A) (x : Tree S A) :
    x = h.form σ v ts ↔ x.tag = h.tag σ ∧
      (∀ i : Fin h.width, x.field i = v i) ∧
      (∀ i : Fin h.arity, x.child i = ts i) := by
  have fv (i : Fin h.width) : (h.form σ v ts).field i = v i := by
    have lt : i.val < S.fields (h.tag σ) := by rw [h.fields]; exact i.isLt
    rw [form,Tree.field,dif_pos lt]; rfl
  have ch (i : Fin h.arity) : (h.form σ v ts).child i = ts i := by
    have lt : i.val < S.args (h.tag σ) := by rw [h.args]; exact i.isLt
    rw [form,Tree.child,dif_pos lt]; rfl
  constructor
  · rintro rfl; exact ⟨rfl,fv,ch⟩
  · rintro ⟨same,fields,children⟩
    refine Tree.ext same ?_ ?_
    · intro i hi
      rw [same,h.fields] at hi
      exact (fields ⟨i,hi⟩).trans (fv _).symm
    · intro i hi
      rw [same,h.args] at hi
      exact (children ⟨i,hi⟩).trans (ch _).symm

end Head

inductive TypeTerm (S : Signature) (Γ : Type) (n : Nat) where
  | var (i : Fin n)
  | node (h : Head S Γ) (v : Fin h.width → Term) (ts : Fin h.arity → TypeTerm S Γ n)

def numbers (A : Axis) (vs : List A.V) (i : Nat) := vs[i]?.getD (A.cast 0)

def TypeTerm.eval (M : Numbers) (σ : Γ) (ι : Integers)
    (roots : Fin n → Tree S M.toAxis) (vs : List M.V) : TypeTerm S Γ n → Tree S M.toAxis
  | .var i => roots i
  | .node h v ts => h.form σ (fun i => (v i).eval M (numbers M.toAxis vs) ι)
      (fun i => (ts i).eval M σ ι roots vs)

namespace Mixed

def listAll {I : Type} (f : I → Option (Mixed S Γ)) : List I → Option (Mixed S Γ)
  | [] => some (.tags fun _ _ => True)
  | i :: is => Mixed.both <$> f i <*> listAll f is

def every (f : Fin n → Option (Mixed S Γ)) := listAll f (List.ofFn id)

theorem every_iff {f : Fin n → Option (Mixed S Γ)} {p : Mixed S Γ} (eq : every f = some p)
    (P : Fin n → Prop) (A : Axis) (ts : List (Tree S A)) (vs : List A.V) (σ : Γ)
    (correct : ∀ i q, f i = some q → (q.holds A ts vs σ ↔ P i)) :
    p.holds A ts vs σ ↔ ∀ i, P i := by
  have aux (is : List (Fin n)) (p : Mixed S Γ) (h : listAll f is = some p) :
      p.holds A ts vs σ ↔ ∀ i ∈ is, P i := by
    induction is generalizing p with
    | nil => cases h; simp [holds]
    | cons i is ih =>
      cases hi : f i <;> cases hs : listAll f is <;> simp [listAll,hi,hs,Seq.seq] at h
      subst p
      rw [holds,correct _ _ hi,ih _ hs,List.forall_mem_cons]
  rw [aux _ _ eq]
  simp

end Mixed
end InvarGenT.Rational
