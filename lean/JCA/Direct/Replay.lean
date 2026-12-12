import JCA.Direct.Fast

namespace JCA.Direct.Fast
open Words Monadic

def readArray (bits : Array Bool) (i : Nat) := bits[i]?.getD false

theorem readBits_eq (bs : List Bool) : readArray bs.toArray = Unary.CNF.lookup bs := by
  funext i
  simp [readArray,Unary.CNF.lookup]

def verify (cs : ThreeSAT.Formula Nat) (bs : List Bool) :=
  (bs.length == 3 * cs.length) && Unary.CNF.accepts (readArray bs.toArray) cs

theorem verify_eq (cs : ThreeSAT.Formula Nat) (bs : List Bool) :
    verify cs bs = Unary.CNF.check cs bs := by
  rw [verify,readBits_eq]
  rfl

/-- Pass the completed table to the closure. Delaying construction until
    the last argument would rebuild the table for every access. -/
def readTable {V : Type} [DecidableEq V] [Hashable V]
    (table : Std.HashMap V Nat) (fallback : Nat) (v : Nat → Bool) (x : V) :=
  v (table.getD x fallback)

def restore {V : Type} [DecidableEq V] [Hashable V] (cs : ThreeSAT.Formula V) (v : Nat → Bool) :=
  let xs := Unary.CNF.names cs
  let table := (Unary.CNF.fill 0 xs).1
  let fallback := xs.length
  readTable table fallback v

theorem restore_eq {V : Type} [DecidableEq V] [Hashable V] (cs : ThreeSAT.Formula V)
    (v : Nat → Bool) : restore cs v = Unary.CNF.restore cs v := by
  funext x
  exact congrArg v (by simpa only [Nat.zero_add] using Unary.CNF.table_get 0 (Unary.CNF.names cs) x)

attribute [local instance] Unary.Guarded.letters
section
variable {A X B : Type} [Subsingleton A] [DecidableEq X] [DecidableEq B]
    [Hashable A] [Hashable X] [Hashable B]
    (cs : CNF B) (gs : List (Guard A X B)) (es : System A X)

@[nospecialize, noinline] def extract (v : Nat → Bool) : (X → List A) × (B → Bool) :=
  let xs := Unary.CNF.names (Unary.Links.build cs gs es)
  let u := readTable (Unary.CNF.fill 0 xs).1 xs.length v
  (Unary.Links.solution gs es u,Unary.Guarded.flags u)

theorem extract_eq (v : Nat → Bool) : extract cs gs es v = Unary.Links.extract cs gs es v := by
  unfold Unary.Links.extract
  rw [← restore_eq]
  rfl
end

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    [Hashable S] [Hashable I] [Subsingleton (Letter rank)]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def fromBits (bs : List Bool) :=
  let ts := leaves rank alphabet n
  let output := extract (clauses U mono ts is D C) (guards ts is)
    (plain U mono is D C) (readArray bs.toArray)
  result U ts output.1 output.2

theorem fromBits_eq (bs : List Bool) :
    fromBits U mono alphabet is D C bs = Direct.fromBits U mono alphabet is D C bs := by
  unfold fromBits
  simp only [extract_eq,readBits_eq]
  rfl

def check (bs : List Bool) :=
  if verify (sat U mono alphabet is D C) bs then some (fromBits U mono alphabet is D C bs)
  else none

variable (A : Alphabet rank) (all : ∀ s, s ∈ alphabet) (cover : ∀ i, i ∈ is)
include A all cover

theorem sound {bs E} (ok : check U mono alphabet is D C bs = some E) :
    JCA.Valid U E ∧ Answers D C (projects E) := by
  rw [check,verify_eq,sat_eq,fromBits_eq] at ok
  split at ok
  · cases ok
    exact fromBits_ok U mono alphabet is D C A all cover (by assumption)
  · contradiction

theorem complete :
    HasPrefixAnswer U D C ↔ ∃ bs E, check U mono alphabet is D C bs = some E := by
  constructor
  · intro yes
    obtain ⟨bs,_,ok⟩ := (certificate U mono alphabet is D C A all cover).mp yes
    exact ⟨bs,_,by rw [check,verify_eq,sat_eq,if_pos ok]⟩
  · rintro ⟨bs,E,ok⟩
    exact ⟨Fin n,E,sound U mono alphabet is D C A all cover ok⟩

end JCA.Direct.Fast
