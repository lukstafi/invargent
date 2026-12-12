import JCA.Repeated.Split

/- A one-rule system. The forward step succeeds. Running the same rule
   backwards fails, but splitting the last blank admits that instance. -/
namespace JCA.Repeated.Checks
open LinearExamples Branching Binary

def rank (_ : Bool) := 0
def letters : Cover Bool := ⟨[false,true],by intro a; cases a <;> simp⟩
def atom {X : Type} (a : Bool) : Pattern rank X := .node a (fun i => nomatch i)

def R : Rules (tags letters rank 1) 1 :=
  table letters rank (fun _ => atom true) (fun _ => atom false) (atom false)

def root : Pattern rank Empty → Bool
  | .hole x => nomatch x
  | .node a _ => a

theorem forward_only {s t : Ground (tags letters rank 1)} (p : R.Reach s t) :
    root t = true → root s = true := by
  induction p with
  | refl => exact id
  | rule => exact fun _ => rfl
  | trans _ _ ih jh => exact fun h => ih (jh h)
  | node => exact id

variable {S : Type} {r : S → Nat} (P : Padding r) (h : Nat)

def ordinary (x y : Bool) := R.row (h := h) P (atom x) (atom y)

def asked (x y : Bool) :=
  Prefix (U h 3) (ordinary P h x y).premise (ordinary P h x y).conclusion [R.fixed P h]

theorem filled (d : Fin h → Ground (tags letters rank 1)) (x : Bool) :
    fill d (atom x) = atom x := by
  rw [atom,fill,atom]; congr 1; funext i; exact nomatch i

theorem forward : asked P h true false :=
  (R.reduction _ _ _).mpr ⟨fun _ => atom false,by
    rw [filled,filled]; exact Rules.Reach.rule (R := R) 0⟩

theorem stationary (x : Bool) : asked P h x x :=
  (R.reduction _ _ _).mpr ⟨fun _ => atom false,.refl _⟩

theorem backward : ¬ asked P h false true := by
  intro ok
  obtain ⟨d,path⟩ := (R.reduction _ _ _).mp ok
  exact Bool.false_ne_true (forward_only path rfl)

theorem backward_split :
    Prefix (U h 3) (ordinary P h false true).premise (ordinary P h false true).conclusion
      [splitSample h (R.arguments P)] :=
  split_success P.alphabet (ordinary P h false true)

end JCA.Repeated.Checks
