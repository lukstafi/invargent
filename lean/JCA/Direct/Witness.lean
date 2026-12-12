import JCA.Monadic.Criterion

namespace JCA.Direct
open Monadic

variable {A C H : Type} [DecidableEq H] [DecidableEq C]
  {d c : Rows A C H}

def Separate (d : Rows A C H) :=
  ∀ z w : C, classes (edges d) (.inl z) = classes (edges d) (.inl w) → z = w

theorem separate {θ} (ok : holds d θ) : Separate d :=
  fun _ _ eq => sameClass (finish_same ok) eq

theorem ends (z : C) (ok : Separate d) :
    ∃ f : Leaf C H → C, (∀ a, f (.inl a) = a) ∧ ConstantOn (edges d) f := by
  classical
  let rep := classes (edges d)
  let pick (r : Leaf C H) :=
    if h : ∃ a : C, rep (.inl a) = r then h.choose else z
  refine ⟨pick ∘ rep,fun a => ?_,fun p m => congrArg pick (classes_ok _ p m)⟩
  have has : ∃ b, rep (.inl b) = rep (.inl a) := ⟨a,rfl⟩
  simp only [Function.comp_apply,pick,dif_pos has]
  exact ok _ _ has.choose_spec

def prefixOf (σ : H → List A) : Leaf C H → List A
  | .inl _ => []
  | .inr x => σ x

def front (σ : H → List A) (t : Term A C H) := t.word ++ prefixOf σ t.leaf

def Match (σ : H → List A) (es : Rows A C H) :=
  ∀ p ∈ es, front σ p.1 = front σ p.2

omit [DecidableEq C] [DecidableEq H] in
theorem holds_split (es : Rows A C H) (θ : H → Ground A C) :
    holds es θ ↔ Match (fun x => (θ x).1) es ∧ ConstantOn (edges es) (finish θ) := by
  have eq (t : Term A C H) : (t.value θ).1 = front (fun x => (θ x).1) t := by
    obtain ⟨w,z|x⟩ := t <;> rfl
  simp only [holds,Match,ConstantOn,edges,List.forall_mem_map,Prod.ext_iff,eq,
    forall_and]
  rfl

theorem join (z : C) (link : Linked d c) (sep : Separate d)
    {σ} (hd : Match σ d) (hc : Match σ c) : ∃ θ, holds d θ ∧ holds c θ := by
  obtain ⟨f,base,connected⟩ := ends z sep
  let θ (x : H) := (σ x,f (.inr x))
  have eq : finish θ = f := by
    funext l
    cases l with
    | inl a => exact (base a).symm
    | inr => rfl
  refine ⟨θ,?_⟩
  rw [holds_split,holds_split,eq]
  exact ⟨⟨hd,connected⟩,hc,transfers link connected⟩

theorem valid_iff [DecidableEq A] (base other : Ground A C) (ne : base ≠ other) :
    Valid d c ↔ Linked d c ∧ Separate d ∧ ∃ σ, Match σ d ∧ Match σ c := by
  rw [criterion base other ne]
  constructor
  · rintro ⟨link,θ,a,b⟩
    exact ⟨link,separate a,_,((holds_split _ _).mp a).1,((holds_split _ _).mp b).1⟩
  · rintro ⟨link,sep,σ,a,b⟩
    exact ⟨link,join base.2 link sep a b⟩

end JCA.Direct
