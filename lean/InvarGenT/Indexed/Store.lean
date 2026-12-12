import InvarGenT.Indexed.Client

namespace InvarGenT.Indexed.Append
open Runtime

inductive Addr where
  | integer (n : Int)
  | seq (xs : List Int)
  | recFn
  | after (xs : List Int)

variable (xs ys : List Int)

def start : Store Addr :=
  Store.push (Store.push (fun _ => Addr.recFn) 5 (.seq ys)) 4 (.seq xs)

def saved := (start xs ys).push 0 .recFn

def fields (a : Int) (as : List Int) (i : Fin cons.ctor.arity) : Addr :=
  if i.val = 0 then .integer a else .seq as

def bindings (zs : List Int) : Runtime.Locals Addr :=
  match zs with
  | [] => []
  | a::as => [(1,.integer a),(2,.seq as)]

def heap : Heap Addr
  | .integer a => .integer a
  | .seq [] => .block nil.ctor Fin.elim0
  | .seq (a::as) => .block cons.ctor (fields a as)
  | .recFn => .closure (saved xs ys) body.erase
  | .after zs => .closure ((saved xs ys).extend (bindings zs))
      (receive (if zs.isEmpty then .var 3 [] else step)).erase

theorem covered : Covered (heap xs ys) (declared signature) := by
  rintro (a|zs|_|zs) k fs eq
  · contradiction
  · cases zs with
    | nil => cases eq; exact ⟨nil,by simp [signature],rfl⟩
    | cons => cases eq; exact ⟨cons,by simp [signature],rfl⟩
  · contradiction
  · contradiction

def ext : External := fun _ _ _ => False
def effects : Calls Addr := fun _ _ _ => False

theorem clean (inv) : Contract inv ext (heap xs ys) effects := fun _ _ _ _ _ bad => bad.elim

def listTy (zs : List Int) := Ty.data 0 [] [zs.length]

theorem stored (inv) (zs : List Int) : Has inv ext (heap xs ys) (.seq zs) (listTy zs) := by
  induction zs with
  | nil =>
    apply Has.close
    exact .block (k := nil.ctor) (fields := Fin.elim0) (0 : Int)
      (fun _ => (0 : Int)) ⟨rfl,by simp [nil,allHold]⟩ (fun i => Fin.elim0 i)
  | cons a as ih =>
    let τ : Val := fun j => if j = 2 then as.length else a
    apply Has.close
    refine .block (k := cons.ctor) (fields := fields a as) (Int.ofNat (as.length+1)) τ
      ⟨rfl,?_⟩ ?_
    · change allHold τ [.le (num 0) k]
      intro test mem
      obtain rfl := List.mem_singleton.mp mem
      exact Int.ofNat_nonneg _
    · intro i
      have : i.val < 2 := i.isLt
      by_cases zero : i.val = 0
      · have eq : i = ⟨0,by decide⟩ := Fin.ext zero
        subst i
        exact .close (.integer a)
      · have eq : i = ⟨1,by decide⟩ := Fin.ext (by simp; omega)
        subst i
        exact ih

theorem inputs (inv) :
    Models (Has inv ext (heap xs ys)) (start xs ys)
      (global [(4,arg xs.length),(5,arg ys.length)]) := by
  rw [global_cons,global_cons]
  apply Models.push
  · apply Models.push
    · exact fun _ _ h => False.elim h
    · rintro _ ⟨_,_,rfl⟩
      exact stored xs ys inv ys
  · rintro _ ⟨_,_,rfl⟩
    exact stored xs ys inv xs

end InvarGenT.Indexed.Append
