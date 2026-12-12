import JCA.Direct.Ranked

namespace JCA.Direct
open Words Monadic

inductive Unknown (I : Type) (n : Nat)
  | shared (x : Fin n)
  | localWord (i : I) (x : Fin n)
  | parameter (i : I) (h : Fin n)
deriving DecidableEq, Repr

variable {A C S I : Type} {rank : S → Nat} {n : Nat}

def connection (i : I) (x : Fin n) (t : Tip C n) : Guard A (Unknown I n) (Wire C I n) :=
  ⟨(.tip x t,true),[.inr (.localWord i x)],match t with
    | .inl _ => []
    | .inr h => [.inr (.parameter i h)]⟩

def connections (ts : List (Tip C n)) (i : I) : List (Guard A (Unknown I n) (Wire C I n)) :=
  (names n).flatMap fun x => ts.map (connection i x)

abbrev Assign (A I : Type) (n : Nat) := Unknown I n → List A
def common (σ : Assign A I n) (x) := σ (.shared x)
def privateWord (σ : Assign A I n) (i x) := σ (.parameter i x)

def Agrees (tips : Fin n → Tip C n) (σ : Assign A I n) (i) :=
  ∀ x, σ (.localWord i x) = prefixOf (privateWord σ i) (tips x)

theorem connections_iff {ts : List (Tip C n)} (all : ∀ t, t ∈ ts) {v : Wire C I n → Bool}
    {tips} (sel : Selects v tips) (σ : Assign A I n) (i) :
    (∀ g ∈ connections ts i, g.Holds σ v) ↔ Agrees tips σ i := by
  have eq (x) (t : Tip C n) :
      (connection i x t).Holds σ v ↔
      (tips x = t → σ (.localWord i x) = prefixOf (privateWord σ i) t) := by
    cases t <;> simp [connection,Guard.Holds,sel.2,prefixOf,privateWord]
  simp only [connections,List.forall_mem_flatMap,List.forall_mem_map,named,all,forall_const,eq]
  exact ⟨fun h x => h x _ rfl,fun h x t same => same ▸ h x⟩

variable (U : Fin n → Prop) [DecidablePred U]
    (mono : Mono rank) (i : I)

def word (p : Flat rank (Fin n)) : Expr (Letter rank) (Unknown I n) :=
  p.word.map Sum.inl ++ match p.leaf with
    | .inl _ => []
    | .inr x => if U x then [.inr (.localWord i x)] else
      [.inr (.shared x),.inr (.localWord i x)]

def equations (es : Constraint rank (Fin n)) :=
  es.map fun e => (word U i (flatten mono e.lhs),word U i (flatten mono e.rhs))

theorem literal_eq {X : Type} (σ : X → List A) (w : List A) :
    Words.eval σ (w.map Sum.inl) = w := by induction w <;> simp_all

variable {i} {tips : Tips rank n} {σ : Assign (Letter rank) I n}
    (ok : Agrees tips σ i)
include ok

theorem word_eq (p : Flat rank (Fin n)) :
    Words.eval σ (word U i p) =
      front (privateWord σ i) (expand (common σ) (fun _ => []) (encode U tips p)) := by
  rw [expand_encode]
  obtain ⟨w,z|x⟩ := p
  · simp [word,literal_eq,front,prefixOf]
  · by_cases u : U x <;>
      simp [word,literal_eq,u,front,chosen,common,ok x]

theorem equations_iff (es : Constraint rank (Fin n)) :
    Satisfies σ (equations U mono i es) ↔
      Match (privateWord σ i) (instanceRows mono U tips (common σ) es) := by
  simp only [Satisfies,equations,Match,instanceRows,realize,rows,side,List.forall_mem_map,
    word_eq U ok]

end JCA.Direct
