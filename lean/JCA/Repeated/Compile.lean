import JCA.Repeated.Program

namespace JCA.Repeated.Program
open Binary

variable {Q : Type}

def Takes (cs : List (Command Q)) (v w : Config Q) :=
  ∃ c ∈ cs, ∃ n m, c.Enabled n m ∧ c.atSide n m false = v ∧ c.atSide n m true = w

theorem from_edges (q r : Q) (i : Instruction Q) (n m : Nat) (w : Config (Option Q)) :
    Takes (i.edges q) (enter ⟨r,n,m⟩) w ↔
      q = r ∧ after n m (i.next n m) = w := by
  cases i <;> simp only [Takes,Instruction.edges,List.mem_cons,List.not_mem_nil,
    or_false,or_and_right,exists_or,exists_eq_left]
  all_goals
    cases n <;> cases m <;>
      simp [Command.Enabled,Act.Allows,Command.atSide,Act.extra,enter,
        Instruction.next,after,clear,Option.elim,and_assoc,exists_and_left]

variable (F : Program Q) (qs : Cover Q)

theorem action (v : Config Q) (w : Config (Option Q)) :
    Takes (F.compile qs).code (enter v) w ↔ after v.left v.right (F.next v) = w := by
  obtain ⟨r,n,m⟩ := v
  constructor
  · rintro ⟨c,mem,x,y,ok,start,finish⟩
    rcases List.mem_append.mp mem with first | body
    · simp [cleanup] at first
      rcases first with rfl|rfl <;> simp [Command.atSide,enter] at start
    · obtain ⟨q,_,part⟩ := List.mem_flatMap.mp body
      obtain ⟨rfl,current⟩ := (from_edges q r (F.code q) n m w).mp ⟨c,part,x,y,ok,start,finish⟩
      exact current
  · intro eq
    obtain ⟨c,mem,rest⟩ := (from_edges r r (F.code r) n m w).mpr ⟨rfl,eq⟩
    exact ⟨c,List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,qs.complete r,mem⟩),rest⟩

theorem push {v : Config Q}
    (h : (F.compile qs).Runs (after v.left v.right (F.next v))) :
    (F.compile qs).Runs (enter v) := by
  obtain ⟨_,mem,_,_,ok,first,last⟩ := (F.action qs v _).mpr rfl
  rw [← first]
  exact .step mem ok (last.symm ▸ h)

theorem run_iff (v : Config Q) : (F.compile qs).Runs (enter v) ↔ F.Halts v := by
  constructor
  · intro h
    generalize eq : enter v = t at h
    induction h generalizing v with
    | done => simp [enter,compile,clear] at eq
    | @step c n m mem ok _ ih =>
      have current := (F.action qs v _).mp ⟨c,mem,n,m,ok,eq.symm,rfl⟩
      cases a : F.next v with
      | none => exact .done a
      | some w =>
        rw [a] at current
        exact .more a (ih w current)
  · intro h
    induction h with
    | done hit => apply F.push; rw [hit]; exact F.cleaned qs _ _
    | more step _ ih => apply F.push; rw [step]; exact ih

end JCA.Repeated.Program
