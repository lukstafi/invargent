import JCA.Monadic.Symbolic

namespace JCA.Monadic
variable {A C H X : Type}

def require (l r : List (Token A X)) (bs : Branches A X) : Branches A X :=
  bs.map fun sys => (l,r)::sys

theorem require_iff {σ : X → List A} {τ k l r bs} :
    Possible σ τ k (require l r bs) ↔
    ∃ sys ∈ bs, ∃ ρ, Agrees k τ ρ ∧
      Words.eval (Sum.elim σ ρ) l = Words.eval (Sum.elim σ ρ) r ∧
      Words.Satisfies (Sum.elim σ ρ) sys := by
  unfold Possible require
  constructor
  · rintro ⟨sys,mem,ρ,h,ok⟩
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨t,m,ρ,h,List.forall_mem_cons.mp ok⟩
  · rintro ⟨t,m,ρ,h,eq,ok⟩
    exact ⟨_,List.mem_map.mpr ⟨t,m,rfl⟩,ρ,h,List.forall_mem_cons.mpr ⟨eq,ok⟩⟩

theorem either {σ : X → List A} {τ k l r} :
    Possible σ τ k (l ++ r) ↔ Possible σ τ k l ∨ Possible σ τ k r := by
  simp only [Possible,List.mem_append,or_and_right,exists_or]

variable [DecidableEq H] [DecidableEq C]

def conclude (es : Table A C H X) : Branches A X :=
  if es.all (fun p => decide (p.1.leaf = p.2.leaf)) then
    [es.map fun p => (p.1.word,p.2.word)]
  else []

def orient (recall : Nat → Table A C H X → Table A C H X → Branches A X)
    (k : Nat) (a b : Entry A C H X) (d c : Table A C H X) : Branches A X :=
  match a.leaf with
  | .inl _ => []
  | .inr x =>
    require (a.word ++ [gap k]) b.word (recall (k+1)
      (bound x [gap k] b.leaf d) (bound x [gap k] b.leaf c))

/-- Each step consumes one premise equation. A guess is needed only
    when two distinct variable leaves could both take a suffix. -/
def emit : Nat → Nat → Table A C H X → Table A C H X → Branches A X
  | _,_,[],c => conclude c
  | 0,_,_::_,_ => []
  | fuel+1,k,(a,b)::d,c =>
    if a.leaf = b.leaf then require a.word b.word (emit fuel k d c)
    else orient (emit fuel) k a b d c ++ orient (emit fuel) k b a d c

theorem conclude_iff (base other : Ground A C) (diff : base ≠ other)
    {k} {c : Table A C H X} (sc : Scoped k c) (σ : X → List A) (τ : Nat → List A) :
    Possible σ τ k (conclude c) ↔ Valid [] (realize σ τ c) := by
  have iff (ρ : Nat → List A) : Valid [] (realize σ ρ c) ↔
      (∀ p ∈ c, p.1.leaf = p.2.leaf) ∧
      Words.Satisfies (Sum.elim σ ρ) (c.map fun p => (p.1.word,p.2.word)) := by
    simp only [Words.Satisfies,List.forall_mem_map]
    constructor
    · intro h
      have all (p) (m : p ∈ c) : expand σ ρ p.1 = expand σ ρ p.2 :=
        (Term.unique base other diff).mp fun θ =>
          h.2 θ (by simp [holds]) _ (List.mem_map.mpr ⟨p,m,rfl⟩)
      exact ⟨fun p m => (show (expand σ ρ p.1).leaf = (expand σ ρ p.2).leaf from congrArg Term.leaf (all p m)),fun p m => congrArg Term.word (all p m)⟩
    · rintro ⟨tips,words⟩
      refine ⟨⟨fun _ => base,by simp [holds]⟩,fun θ _ => ?_⟩
      rw [holds,realize,List.forall_mem_map]
      intro p m
      simp only [expand,tips p m,words p m]
  unfold conclude
  split
  · rename_i h
    have tips : ∀ p ∈ c, p.1.leaf = p.2.leaf :=
      fun p m => of_decide_eq_true (List.all_eq_true.mp h p m)
    constructor
    · rintro ⟨sys,mem,ρ,agree,ok⟩
      obtain rfl := List.mem_singleton.mp mem
      rw [sc σ τ ρ agree]
      exact (iff _).mpr ⟨tips,ok⟩
    · intro ok
      exact ⟨_,.head _,τ,fun _ _ => rfl,((iff _).mp ok).2⟩
  · rename_i no
    refine ⟨fun ⟨_,m,_⟩ => (List.not_mem_nil m).elim,fun ok => (no ?_).elim⟩
    exact List.all_eq_true.mpr fun p m => decide_eq_true (((iff _).mp ok).1 p m)

end JCA.Monadic
