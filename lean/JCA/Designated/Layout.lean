import JCA.Designated.Clauses
import JCA.Maximal.Words

namespace JCA.Designated.Clauses
open Pattern Certificate

variable {m q n : Nat}

def literals (m : Nat) : List (Literal m) :=
  (names m).map (fun i => (i,false)) ++ (names m).map (fun i => (i,true))

def queries (m q : Nat) : List (Query m q) :=
  (literals m).map .inl ++ (names q).map .inr

@[simp] theorem mem_literals (l : Literal m) : l ∈ literals m := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [literals]

@[simp] theorem mem_queries (r : Query m q) : r ∈ queries m q := by
  cases r <;> simp [queries]

theorem nodup_map {X Y : Type} {xs : List X} {f : X → Y}
    (nd : xs.Nodup) (inj : ∀ {i j}, f i = f j → i = j) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp fun ne e => ne (inj e))

theorem queries_nd (m q) : (queries m q).Nodup := by
  have namesND := Maximal.Samples.names_nodup
  have nd : (literals m).Nodup := by
    refine List.pairwise_append.mpr ⟨nodup_map (namesND _) (fun e => (Prod.mk.inj e).1),
      nodup_map (namesND _) (fun e => (Prod.mk.inj e).1),?_⟩
    simp
  refine List.pairwise_append.mpr ⟨nodup_map nd Sum.inl.inj,
    nodup_map (namesND _) Sum.inr.inj,?_⟩
  intro a ma b mb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
  exact fun e => nomatch e

structure Layout (m q n : Nat) where
  input : Bool → Fin n
  carrier : Literal m → Fin n
  ask : Query m q → Fin n
  distinct : input false ≠ input true
  separate : ∀ {i j}, carrier i = carrier j → i = j
  unique : ∀ {r t}, ask r = ask t → r = t
  sees : ∀ b i, input b < carrier i
  outside : ∀ b r, input b ≠ ask r

def code (l : Literal m) : Nat := if l.2 then m + l.1.val else l.1.val

def index : Query m q → Nat
  | .inl l => code l
  | .inr c => m+m+c.val

theorem code_lt (l : Literal m) : code l < m+m := by unfold code; split <;> omega

theorem code_inj {l k : Literal m} (h : code l = code k) : l = k := by
  obtain ⟨i,b⟩ := l
  obtain ⟨j,c⟩ := k
  cases b <;> cases c <;> simp [code] at h ⊢ <;> omega

theorem index_lt (r : Query m q) : index r < m+m+q := by
  cases r with
  | inl l => exact Nat.lt_of_lt_of_le (code_lt l) (Nat.le_add_right ..)
  | inr c => rw [index]; omega

theorem index_inj {r t : Query m q} (h : index r = index t) : r = t := by
  cases r with
  | inl l =>
    cases t with
    | inl k => exact congrArg _ (code_inj h)
    | inr c => have := code_lt l; rw [index,index] at h; omega
  | inr c =>
    cases t with
    | inl k => have := code_lt k; rw [index,index] at h; omega
    | inr d => congr 1; rw [index,index] at h; omega

def count (m q : Nat) := 2 + (m+m) + (m+m+q)

/-- Two input positions, two carriers per variable, two polarity
    requests per variable and one final request per clause. -/
def layout (m q : Nat) (early : Bool) : Layout m q (count m q) where
  input b := ⟨(if early then m+m+q else 0) + b.toNat,
    by unfold count; cases b <;> cases early <;> simp <;> omega⟩
  carrier l := ⟨(if early then m+m+q else 0) + 2 + code l,
    by have := code_lt l; unfold count; split <;> omega⟩
  ask r := ⟨(if early then 0 else 2 + (m+m)) + index r,
    by have := index_lt r; unfold count; split <;> omega⟩
  distinct := by simp
  separate := by intro i j; simp; exact code_inj
  unique := by intro i j; simp; exact index_inj
  sees := by intro b l; cases b <;> simp <;> omega
  outside := by
    intro b r
    have := index_lt r
    cases b <;> cases early <;> simp <;> omega

end JCA.Designated.Clauses
