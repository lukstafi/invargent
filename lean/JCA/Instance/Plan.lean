import JCA.Instance.Enumeration

namespace JCA.Binary.Problem
open BinaryJCA.OneConstant

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

def Use.side {i : I} : R.Use i → Bool
  | .hyp _ _ b => b
  | .last => false

theorem Use.mode_side {i : I} {u v : R.Use i}
    (mode : u.mode = v.mode) (side : u.side = v.side) : u = v := by
  cases u with
  | last =>
    cases v with
    | last => rfl
    | hyp k h => exact ((Nat.ne_of_gt (R.range _ _ h).1) mode.symm).elim
  | hyp k h b =>
    cases v with
    | last => exact ((Nat.ne_of_gt (R.range _ _ h).1) mode).elim
    | hyp j _ c =>
      change k = j at mode
      change b = c at side
      subst j c
      rfl

namespace Index

variable (E : R.Index)

def keep (R : Problem L H) (j : I) : Coord H I → Bool
  | .inl _ => true
  | .inr (i,_) => !(R.group j == R.group i && decide (R.stage j ≤ R.stage i))

theorem keep_iff (j : I) (c : Coord H I) :
    keep R j c = true ↔ R.Protects j c := by
  rcases c with x | ⟨i,b⟩ <;> simp [keep, Protects, Available]
  by_cases same : R.group j = R.group i <;> simp [same]

def protectedList (j : I) : List (Coord H I) := E.coords.items.filter (keep R j)

theorem protectedList_iff (j : I) (c : Coord H I) :
    c ∈ E.protectedList j ↔ R.Protects j c := by
  rw [protectedList, List.mem_filter, keep_iff, and_iff_right (E.coords.complete c)]

private theorem label_inj {n m : Nat} (h : (label n : Raw) = label m) : n = m := by
  have eq := congrArg (state (n+m+1)) h
  rw [label_state _ _ (by omega), label_state _ _ (by omega)] at eq
  exact BinaryJCA.State.tag.inj eq

variable [DecidableEq I]

/-- The first label identifies the goal and the second its template.
    Mode 0 belongs to the end use. The final leaf distinguishes sides. -/
def identifier (e : R.Edge) : Raw :=
  .fork (label (E.goals.number e.1)) (.fork (label e.2.mode) (if e.2.side then generator else .a))

theorem identifier_inj {e f : R.Edge} (h : E.identifier e = E.identifier f) : e = f := by
  obtain ⟨i,u⟩ := e
  obtain ⟨j,v⟩ := f
  obtain ⟨a,b⟩ := BinaryJCA.Tree.fork.inj h
  have heads : i = j := E.goals.number_inj (label_inj a)
  subst j
  obtain ⟨c,d⟩ := BinaryJCA.Tree.fork.inj b
  have side : u.side = v.side := by
    change (if u.side then generator else .a : Raw) = (if v.side then generator else .a) at d
    cases x : u.side <;> cases y : v.side <;> simp_all [generator]
  exact congrArg (Sigma.mk i) (Use.mode_side (label_inj c) side)

theorem identifier_one (e : R.Edge) : One (E.identifier e) := by
  unfold identifier
  split <;> simp [generator]

def plan : R.Plan where
  listing := E.protectedList
  exactList := E.protectedList_iff
  identifier := E.identifier
  injective := E.identifier_inj
  single := E.identifier_one

end Index

theorem plan_exists (R : Problem L H) (data : Cover H) : Nonempty R.Plan := by
  classical
  let E : R.Index := ⟨goalCover L,data,fun _ _ => inferInstance⟩
  exact ⟨E.plan⟩

end JCA.Binary.Problem
