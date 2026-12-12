import JCA.StackLog.Parse

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

variable (M : List (Edge Q A)) (qs : Binary.Cover Q) (as : Binary.Cover A)

def ops : Binary.Cover (Op A) where
  items := [.stay,.empty] ++ as.items.map .push ++ as.items.map .pop
  complete := by intro m; cases m <;> simp [as.complete]

def indices := List.ofFn (id : Fin M.length → _)

@[simp] theorem mem_indices (i : Fin M.length) : i ∈ indices M :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

def states : Binary.Cover (Kind M) where
  items := [.raw,.step,.trace,.accept,.bad] ++ as.items.map .letter ++
    (ops as).items.map .column ++ (indices M).map .first ++ (indices M).map .second
  complete := by intro s; cases s <;> simp [as.complete,(ops as).complete]

def tokens : Binary.Cover (Token M) where
  items := [.bottom,.nil,.stop] ++ qs.items.map .state ++ as.items.map .symbol ++
    (ops as).items.map .move ++ (indices M).map .use
  complete := by intro s; cases s <;> simp [as.complete,qs.complete,(ops as).complete]

theorem states_length :
    (states M as).items.length = 7 + 3 * as.items.length + 2 * M.length := by
  simp [states,ops,indices]; omega

theorem tokens_length : (tokens M qs as).items.length =
    5 + qs.items.length + 3 * as.items.length + M.length := by
  simp [tokens,ops,indices]; omega

variable [DecidableEq A]

def parser : TreeTest.Machine (Token M) (Kind M) :=
  ⟨tokens M qs as,states M as,start M,join M⟩

theorem table (t : Log M) : (parser M qs as).eval t = parse M t := by
  induction t <;> simp_all [TreeTest.Machine.eval,parse] <;> rfl

end JCA.StackLog
