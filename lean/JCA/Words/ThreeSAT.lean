import JCA.Words.Reduction

namespace JCA.Words.ThreeSAT
variable {A X : Type}

abbrev Literal (X : Type) := X × Bool
abbrev Clause (X : Type) := Literal X × Literal X × Literal X
abbrev Formula (X : Type) := List (Clause X)

def TrueAt (v : X → Bool) (l : Literal X) := v l.1 = l.2
def SatAt (v : X → Bool) (c : Clause X) :=
  TrueAt v c.1 ∨ TrueAt v c.2.1 ∨ TrueAt v c.2.2

def Sat (cs : Formula X) := ∃ v, ∀ c ∈ cs, SatAt v c

/-- Repeating a clause repeats the same equation, so both copies may
    share its slack variable. -/
abbrev Var (X : Type) := Literal X ⊕ Clause X

def sign (g : A) (x : X) : Expr A (Var X) × Expr A (Var X) :=
  ([.inr (.inl (x,true)),.inr (.inl (x,false))],[.inl g])

def slack (g : A) (c : Clause X) : Expr A (Var X) × Expr A (Var X) :=
  ([.inr (.inl c.1),.inr (.inl c.2.1),.inr (.inl c.2.2)],[.inl g,.inr (.inr c)])

def block (g : A) (c : Clause X) : System A (Var X) :=
  [sign g c.1.1,sign g c.2.1.1,sign g c.2.2.1,slack g c]

def encode (g : A) (cs : Formula X) := cs.flatMap (block g)

def word (g : A) (v : X → Bool) (l : Literal X) : List A :=
  if v l.1 = l.2 then [g] else []

def valuation (g : A) (v : X → Bool) : Var X → List A
  | .inl l => word g v l
  | .inr c => (word g v c.1 ++ word g v c.2.1 ++ word g v c.2.2).tail

theorem expand_sign (g : A) (v : X → Bool) (x : X) :
    word g v (x,true) ++ word g v (x,false) = [g] := by
  cases h : v x <;> simp [word,h]

theorem expand_slack (g : A) (v : X → Bool) (c : Clause X)
    (ok : SatAt v c) :
    word g v c.1 ++ (word g v c.2.1 ++ word g v c.2.2) = g :: valuation g v (.inr c) := by
  by_cases a : TrueAt v c.1
  · simp [valuation,word,TrueAt] at a ⊢; simp [a]
  by_cases b : TrueAt v c.2.1
  · simp [TrueAt] at a b
    simp [valuation,word,a,b]
  have d := (ok.resolve_left a).resolve_left b
  simp [TrueAt] at a b d
  simp [valuation,word,a,b,d]

theorem forward {cs : Formula X} (g : A) (v : X → Bool) (ok : ∀ c ∈ cs, SatAt v c) :
    Satisfies (valuation g v) (encode g cs) := by
  intro e mem
  obtain ⟨c,h,inside⟩ := List.mem_flatMap.mp mem
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl
  all_goals simp only [sign,slack,eval_var,eval_letter,eval_nil,List.append_nil]
  · exact expand_sign g v _
  · exact expand_sign g v _
  · exact expand_sign g v _
  · exact expand_slack g v c (ok _ h)

end JCA.Words.ThreeSAT

namespace JCA.Words.ThreeSAT
variable {A X : Type} {g : A} {σ : Var X → List A}

def assignment (σ : Var X → List A) (x : X) := !(σ (.inl (x,true))).isEmpty

theorem read_sign (l : Literal X)
    (eq : eval σ (sign g l.1).1 = eval σ (sign g l.1).2) :
    σ (.inl l) = word g (assignment σ) l := by
  obtain ⟨x,b⟩ := l
  simp only [sign,eval_var,eval_letter,eval_nil,List.append_nil] at eq
  cases pos : σ (.inl (x,true)) with
  | nil =>
    rw [pos,List.nil_append] at eq
    cases b <;> simp [word,assignment,pos,eq]
  | cons a u =>
    rw [pos,List.cons_append] at eq
    obtain ⟨rfl,rest⟩ := List.cons.inj eq
    obtain ⟨rfl,neg⟩ := List.append_eq_nil_iff.mp rest
    cases b <;> simp [word,assignment,pos,neg]

theorem backward {cs : Formula X} (ok : Satisfies σ (encode g cs)) :
    ∀ c ∈ cs, SatAt (assignment σ) c := by
  intro c h
  have localEq : Satisfies σ (block g c) :=
    fun e he => ok e (List.mem_flatMap.mpr ⟨c,h,he⟩)
  simp only [Satisfies,block,List.forall_mem_cons,List.forall_mem_nil,and_true] at localEq
  obtain ⟨a,b,d,sl⟩ := localEq
  simp only [slack,eval_var,eval_letter,eval_nil,List.append_nil] at sl
  rw [read_sign c.1 a,read_sign c.2.1 b,read_sign c.2.2 d] at sl
  by_cases l : TrueAt (assignment σ) c.1
  · exact .inl l
  by_cases m : TrueAt (assignment σ) c.2.1
  · exact .inr (.inl m)
  by_cases r : TrueAt (assignment σ) c.2.2
  · exact .inr (.inr r)
  simp only [TrueAt] at l m r
  simp [word,l,m,r] at sl

theorem word_reduction (g : A) (cs : Formula X) : Solvable (encode g cs) ↔ Sat cs := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨assignment σ,backward h⟩
  · rintro ⟨v,h⟩
    exact ⟨valuation g v,forward g v h⟩

/-- This uses one unary symbol in the emitted system, independent of
    how many other unary symbols the target signature admits. -/
theorem jca_reduction {S : Type} {rank : S → Nat} (s : Signature rank)
    (mono : ∀ a, rank a ≤ 1) (cs : Formula X) :
    let b := compile (encode s.g cs)
    HasAnswer (b.D s) (b.C s) ↔ Sat cs :=
  (reduction s mono _).trans (word_reduction _ _)

end JCA.Words.ThreeSAT
