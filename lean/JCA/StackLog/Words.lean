import JCA.StackLog.Projection

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

variable (M : List (Edge Q A))

inductive Token where
  | state (q : Q) | symbol (a : A) | bottom | nil
  | use (i : Fin M.length) | move (op : Op A) | stop
  deriving DecidableEq

abbrev Log := Data (Token M)

/-- The first symbol is nearest the hole. Pushing changes the
    bottom leaf of the written tree, with the rest kept verbatim. -/
def extend : List A → Log M → Log M
  | [], t => t
  | a::w, t => extend w (.fork (.leaf (.symbol a)) t)

def word (w : List A) : Log M := extend M w (.leaf .bottom)

def decode : Log M → List A
  | .fork (.leaf (.symbol a)) s => decode s ++ [a]
  | _ => []

theorem decode_extend (w : List A) (t : Log M) :
    decode M (extend M w t) = decode M t ++ w := by
  induction w generalizing t with
  | nil => simp [extend]
  | cons a w ih => rw [extend,ih,decode,List.append_assoc]; rfl

theorem decode_word (w : List A) : decode M (word M w) = w := by
  rw [word,decode_extend]; rfl

theorem word_inj {u v : List A} (e : word M u = word M v) : u = v := by
  simpa only [decode_word] using congrArg (decode M) e

def record (s : Config Q A) : Log M :=
  .fork (.fork (.leaf (.state s.state)) (word M s.left)) (word M s.right)

theorem record_inj {x y : Config Q A} (e : record M x = record M y) : x = y := by
  cases x
  cases y
  simp [record] at e
  obtain ⟨⟨rfl,a⟩,b⟩ := e
  rw [word_inj M a,word_inj M b]

def image (z : Config Q A) (b : Bool) : Token M → Log M
  | .use i => .leaf (.state (if b then (M.get i).tgt else (M.get i).src))
  | .move (.push a) => word M (if b then [a] else [])
  | .move (.pop a) => word M (if b then [] else [a])
  | .move _ => word M []
  | .stop => if b then .leaf .nil else .fork (record M z) (.leaf .nil)
  | t => .leaf t

abbrev read (z : Config Q A) (b : Bool) := Projection.apply (image M z b)

variable (z : Config Q A) (b : Bool)

@[simp] theorem read_fork (l r : Log M) :
    read M z b (.fork l r) = .fork (read M z b l) (read M z b r) := rfl

@[simp] theorem read_leaf (t : Token M) : read M z b (.leaf t) = image M z b t := rfl

theorem read_extend (w : List A) (t : Log M) :
    read M z b (extend M w t) = extend M w (read M z b t) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => rw [extend,ih,extend]; rfl

theorem read_word (w : List A) : read M z b (word M w) = word M w :=
  read_extend M z b _ _

theorem read_record (x : Config Q A) : read M z b (record M x) = record M x := by
  unfold record
  rw [read_fork,read_fork,read_word,read_word]
  rfl

theorem closed (t : Token M) : read M z b (image M z b t) = image M z b t := by
  cases t with
  | move op => cases op <;> apply read_word
  | stop =>
    cases b
    · change read M z false (.fork (record M z) (.leaf .nil)) = _
      rw [read_fork,read_record]
      rfl
    · rfl
  | _ => rfl

end JCA.StackLog
