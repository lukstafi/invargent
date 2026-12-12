import JCA.LocalSlots.Transport

namespace JCA.LocalSlots.Ranked
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {k p d : Nat}

/-- Reserve k symbols at each arity from zero to p. -/
abbrev Code (k p : Nat) := Fin k × Fin (p+1)

def rank (k p : Nat) (u : Code k p) := u.2.val

def syms (k p : Nat) : Roster (Code k p) :=
  Fixed.enumerate ⟨(List.ofFn (id : Fin k → _)).flatMap fun x =>
    (List.ofFn (id : Fin (p+1) → _)).map (Prod.mk x),by
      rintro ⟨a,b⟩
      exact List.mem_flatMap.mpr ⟨a,List.mem_ofFn.mpr ⟨_,rfl⟩,
        List.mem_map.mpr ⟨b,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩⟩

structure Key (r : S → Nat) (k p : Nat) where
  id : S → Fin k
  inj : ∀ a b, id a = id b → a = b
  small : ∀ s, r s ≤ p

def number [DecidableEq S] (a : Roster S) (len : a.items.length ≤ k)
    (arity : ∀ s, r s ≤ p) : Key r k p where
  id s := Fin.castLE len (Restricted.lookup a s)
  inj := by
    intro s t h
    apply a.key_inj
    rw [← Restricted.lookup_key,← Restricted.lookup_key]
    exact Fin.ext (congrArg (@Fin.val k) h)
  small := arity

namespace Key
variable (A : Key r k p) (P : Program r X)

def label (s : S) : Code k p := (A.id s,⟨r s,Nat.lt_succ_of_le (A.small s)⟩)

def encode : Frames r (rank k p) where
  frame s := node (A.label s) hole

def rename : Program (rank k p) X where
  xs := P.xs
  β := P.β
  γ := P.γ
  beta := P.beta
  gamma := P.gamma
  K i x := A.encode.term (P.K i x)
  U i y := A.encode.term (P.U i y)

theorem same_height (q : Pattern r H) : Decision.height (A.encode.term q) = Decision.height q := by
  induction q <;> simp_all [encode,Frames.term,sub,Decision.height]
  rfl

theorem bounded (ht : Restricted.Bounded P d) : Restricted.Bounded (A.rename P) d := by
  intro i
  simp only [rename,same_height]
  exact ht i

theorem separate (sep : Restricted.NoCross P) : Restricted.NoCross (A.rename P) :=
  fun i => ⟨apart_lift A.encode (sep i).1,apart_lift A.encode (sep i).2⟩

def up : Frames P.rank (A.rename P).rank where
  frame
    | .original s => node (.original (A.label s)) hole
    | .tag => node .tag hole
    | .field i => node (.field i) hole
    | .result => node .result hole
    | .arrow => node .arrow hole

theorem keeps_up : (A.up P).Keeps := by
  intro s i
  cases s <;> exact ⟨i,rfl⟩

theorem upward (q : Pattern r H) :
    (A.up P).term (P.extend.term q) = (A.rename P).extend.term (A.encode.term q) := by
  induction q with
  | hole => rfl
  | node s f ih =>
    simp only [up,Program.extend,Frames.term,sub,encode] at *
    exact congrArg _ (funext ih)

theorem lift_accept {q : X → P.Term H} (ok : Restricted.Accept P q) :
    Restricted.Accept (A.rename P) (fun x => (A.up P).term (q x)) := by
  intro i
  have h := carry P _ (A.keeps_up P) ok i
  simp only [Restricted.intro,Restricted.use,upward] at h
  exact h

end Key
end JCA.LocalSlots.Ranked
