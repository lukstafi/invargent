import JCA.Monadic.Correct

namespace JCA.Monadic
variable {A C H X Y I : Type}

abbrev Menu (A X : Type) := List (Words.System A X)

def product (as bs : Menu A X) : Menu A X :=
  as.flatMap fun x => bs.map (fun y => x ++ y)

def combine (parts : I → Menu A X) : List I → Menu A X
  | [] => [[]]
  | i :: is => product (parts i) (combine parts is)

def Accepts (σ : X → List A) (bs : Menu A X) :=
  ∃ sys ∈ bs, Words.Satisfies σ sys

theorem product_iff {as bs : Menu A X} {σ} :
    Accepts σ (product as bs) ↔ Accepts σ as ∧ Accepts σ bs := by
  constructor
  · rintro ⟨s,m,ok⟩
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have q := List.forall_mem_append.mp ok
    exact ⟨⟨x,hx,q.1⟩,⟨y,hy,q.2⟩⟩
  · rintro ⟨⟨x,hx,h⟩,⟨y,hy,g⟩⟩
    exact ⟨x ++ y,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,
      List.forall_mem_append.mpr ⟨h,g⟩⟩

theorem combine_iff {parts : I → Menu A X} {is σ} :
    Accepts σ (combine parts is) ↔ ∀ i ∈ is, Accepts σ (parts i) := by
  induction is with
  | nil => simp [combine,Accepts,Words.Satisfies]
  | cons i is ih => rw [combine,product_iff,ih,List.forall_mem_cons]

def rename (f : X → Y) (bs : Menu A X) : Menu A Y :=
  bs.map fun sys => sys.map fun p =>
    (p.1.map (Sum.map id f), p.2.map (Sum.map id f))

theorem rename_iff {σ : Y → List A} (f : X → Y) (bs : Menu A X) :
    Accepts σ (rename f bs) ↔ Accepts (σ ∘ f) bs := by
  have eq (w : Words.Expr A X) :
      Words.eval σ (w.map (Sum.map id f)) = Words.eval (σ ∘ f) w := by
    induction w with
    | nil => rfl
    | cons a w ih => cases a <;> simp [ih]
  constructor
  · rintro ⟨s,m,ok⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    refine ⟨y,hy,?_⟩
    simpa only [Words.Satisfies,List.forall_mem_map,eq] using ok
  · rintro ⟨s,m,ok⟩
    refine ⟨_,List.mem_map.mpr ⟨s,m,rfl⟩,?_⟩
    simpa only [Words.Satisfies,List.forall_mem_map,eq] using ok

abbrev Variables (X I : Type) := X ⊕ (I × Nat)

def inject (i : I) : X ⊕ Nat → Variables X I :=
  Sum.map id (fun j => (i,j))

def joint (is : List I) (parts : I → Branches A X) :=
  combine (fun i => rename (inject i) (parts i)) is

theorem extract {is : List I} {parts : I → Branches A X}
    (cover : ∀ i, i ∈ is) {σ} (ok : Accepts σ (joint is parts)) (i : I) :
    Possible (fun x => σ (.inl x)) (fun _ => []) 0 (parts i) := by
  obtain ⟨s,m,h⟩ := (rename_iff _ _).mp (combine_iff.mp ok i (cover i))
  refine ⟨s,m,fun j => σ (.inr (i,j)),fun _ ht => (Nat.not_lt_zero _ ht).elim,?_⟩
  have eq : σ ∘ inject i =
      Sum.elim (fun x => σ (.inl x)) (fun j => σ (.inr (i,j))) := by
    funext x; cases x <;> rfl
  rwa [eq] at h

theorem joint_iff {is : List I} (cover : ∀ i, i ∈ is) (parts : I → Branches A X) :
    (∃ σ, Accepts σ (joint is parts)) ↔
      ∃ μ, ∀ i, Possible μ (fun _ => []) 0 (parts i) := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨_,extract cover h⟩
  · rintro ⟨μ,h⟩
    have pick (i) : ∃ τ, Accepts (Sum.elim μ τ) (parts i) := by
      obtain ⟨s,m,τ,_,ok⟩ := h i
      exact ⟨τ,s,m,ok⟩
    let σ : Variables X I → List A := Sum.elim μ fun p => (pick p.1).choose p.2
    refine ⟨σ,combine_iff.mpr fun i _ => (rename_iff _ _).mpr ?_⟩
    have eq : σ ∘ inject i = Sum.elim μ (pick i).choose := by
      funext x; cases x <;> rfl
    rw [eq]
    exact (pick i).choose_spec

end JCA.Monadic
