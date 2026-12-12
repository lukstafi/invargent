import JCA.Restricted.SetData

namespace JCA.Restricted.Grid
open Binary Binary.Signature Branching Pattern Programs

def parts : Raw → List Raw
  | .fork l r => .fork l r :: (parts l ++ parts r)
  | x => [x]

theorem self (t : Raw) : t ∈ parts t := by
  cases t <;> simp [parts]

theorem under {t u : Raw} (h : u ∈ parts t) : ∀ v ∈ parts u, v ∈ parts t := by
  induction t with
  | fork l r ih jh =>
    rw [parts,List.mem_cons,List.mem_append] at h
    rcases h with rfl | e | e
    · exact fun _ hv => hv
    · exact fun v hv => List.mem_cons_of_mem _ (List.mem_append_left _ (ih e _ hv))
    · exact fun v hv => List.mem_cons_of_mem _ (List.mem_append_right _ (jh e _ hv))
  | a | b | hole => simp [parts] at h; subst u; exact fun _ hv => hv

abbrev V (t : Raw) := {u // u ∈ parts t}

def vars (t : Raw) : Cover (V t) := ⟨(parts t).attach,List.mem_attach _⟩
def root (t : Raw) : V t := ⟨t,self t⟩

variable {t : Raw}

/-- For a node u, name its immediate children by their subtrees. -/
def shape : V t → Term (V t)
  | ⟨.a,_⟩ | ⟨.b,_⟩ => leaf
  | ⟨.hole e,_⟩ => nomatch e
  | ⟨.fork l r,h⟩ => fork
      (hole ⟨l,under h _ (by simp [parts,self l])⟩)
      (hole ⟨r,under h _ (by simp [parts,self r])⟩)

/-- Row zero writes each variable twice. Row one writes that variable
    and its shallow defining expression. -/
def side (i : Bool) (p : V t × Bool) : Term (V t) :=
  if i && p.2 then shape p.1 else hole p.1

variable {S : Type} {r : S → Nat} (F : Frames arity r)

def solution (v : V t) : Tree r := F.tree (ground v.val)

theorem eval_shape (v : V t) : (shape v).eval (fun x => ground x.val) = ground v.val := by
  rcases v with ⟨(_|_|x|⟨l,u⟩),_⟩
  · simp only [shape,leaf,eval,ground,atom]; congr 1; funext i; exact nomatch i
  · simp only [shape,leaf,eval,ground,atom]; congr 1; funext i; exact nomatch i
  · exact nomatch x
  · rw [shape,fork,eval,ground,pair]
    congr 1; funext j; split <;> rfl

theorem eval_side (i : Bool) (p : V t × Bool) :
    (F.term (side i p)).eval (solution F) = solution F p.1 := by
  unfold solution
  rw [Frames.eval_term,side]
  split
  · rw [eval_shape]
  · rfl

theorem determined {θ : V t → Tree r}
    (eq : ∀ v, θ v = (F.term (shape v)).eval θ) : θ = solution F := by
  funext v
  obtain ⟨u,h⟩ := v
  induction u with
  | a | b =>
    rw [eq,← eval_side F true (t := t) (⟨_,h⟩,true)]
    simp only [side,Bool.and_self,if_true]
    apply congr_eval
    intro x occ
    obtain ⟨i,_⟩ := F.occurs_of_term occ
    exact nomatch i
  | hole x => exact nomatch x
  | fork l u ih jh =>
    rw [eq,← eval_side F true (t := t) (⟨_,h⟩,true)]
    simp only [side,Bool.and_self,if_true]
    apply congr_eval
    intro x occ
    obtain ⟨i,a⟩ := F.occurs_of_term occ
    rcases two i with rfl | rfl
    · change x = _ at a
      subst x; apply ih
    · change x = _ at a
      subst x; apply jh

theorem common {θ ρ : V t → Tree r}
    (eq : ∀ p, (F.term (side false p)).eval θ = (F.term (side true p)).eval ρ) :
    θ = solution F ∧ ρ = solution F := by
  have same : θ = ρ := funext fun v => eq (v,false)
  subst ρ
  have ok := determined F (θ := θ) (fun v => eq (v,true))
  exact ⟨ok,ok⟩

end JCA.Restricted.Grid
