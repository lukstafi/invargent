import JCA.Repeated.Request

namespace JCA.Repeated
open Pattern LinearExamples Certificate

variable {h p : Nat} {S : Type} {r : S → Nat}

inductive Coord (h p : Nat) where
  | data (i : Fin h)
  | saved
  | input (i : Fin p)
  | output
  deriving DecidableEq

abbrev Names (h p : Nat) := Fin (h + p + 2)

def pos : Coord h p → Names h p
  | .data i => ⟨i.val,by omega⟩
  | .saved => ⟨h,by omega⟩
  | .input j => ⟨h+1+j.val,by omega⟩
  | .output => ⟨h+1+p,by omega⟩

def unpack (x : Names h p) : Coord h p :=
  if d : x.val < h then .data ⟨x.val,d⟩ else
  if e : x.val = h then .saved else
  if i : x.val < h+1+p then .input ⟨x.val-(h+1),by omega⟩ else .output

@[simp] theorem unpack_pos (c : Coord h p) : unpack (pos c) = c := by
  cases c with
  | data i => simp [unpack,pos,i.isLt]
  | saved => simp [unpack,pos]
  | input i =>
    simp only [unpack,pos,dif_neg (by omega : ¬ h + 1 + i.val < h),
      dif_neg (by omega : h + 1 + i.val ≠ h),dif_pos (by omega : h + 1 + i.val < h + 1 + p)]
    congr 1; apply Fin.ext; dsimp; omega
  | output =>
    simp only [unpack,pos,dif_neg (by omega : ¬ h + 1 + p < h),
      dif_neg (by omega : h + 1 + p ≠ h),dif_neg (by omega : ¬ h + 1 + p < h + 1 + p)]

@[simp] theorem pos_unpack (x : Names h p) : pos (unpack x) = x := by
  apply Fin.ext
  unfold unpack
  split
  · rfl
  · split
    · simp only [pos]; omega
    · split <;> simp only [pos] <;> omega

theorem by_coord {P : Names h p → Prop} (x : Names h p)
    (f : ∀ c, P (pos c)) : P x := by rw [← pos_unpack x]; exact f _

def U (h p : Nat) (x : Names h p) : Prop := h < x.val ∧ x.val < h+1+p

@[simp] theorem u_input (i : Fin p) : U h p (pos (.input i)) := by
  unfold U; simp only [pos]; omega

theorem universal {x : Names h p} (hx : U h p x) : ∃ i, x = pos (.input i) := by
  have hi : (unpack x) = .input ⟨x.val-(h+1),by unfold U at hx; omega⟩ := by
    unfold U at hx
    simp only [unpack,dif_neg (by omega : ¬ x.val < h),dif_neg (by omega : x.val ≠ h),
      dif_pos hx.2]
  exact ⟨_,(pos_unpack x).symm.trans (congrArg pos hi)⟩

def dataAt (p : Nat) (i : Fin h) : Names h p := pos (.data i)
def savedAt (h p : Nat) : Names h p := pos .saved
def inputAt (h : Nat) (i : Fin p) : Names h p := pos (.input i)
def outputAt (h p : Nat) : Names h p := pos .output

def resultAt (p : Nat) (i : Option (Fin h)) : Names h p :=
  withResult (dataAt p) (savedAt h p) i

namespace Request

variable (Q : Request r h p)

def premise : Constraint r (Names h p) :=
  (names p).map fun i => ⟨hole (inputAt h i), (Q.left i).sub (fun j => hole (dataAt p j))⟩

def conclusion : Constraint r (Names h p) :=
  [⟨hole (outputAt h p), Q.target.sub (fun j => hole (resultAt p j))⟩]

theorem pre (g : Names h p → Tree r) :
    Holds Q.premise g ↔ ∀ i, g (inputAt h i) = Q.ask (fun j => g (dataAt p j)) i := by
  simp [premise,Holds,ask,eval,eval_sub]

theorem post (g : Names h p → Tree r) :
    Holds Q.conclusion g ↔ g (outputAt h p) =
      Q.result (fun j => g (dataAt p j)) (g (savedAt h p)) := by
  have eq : (fun j => g (resultAt p j)) = withResult (fun j => g (dataAt p j)) (g (savedAt h p)) :=
    funext fun j => by cases j <;> rfl
  simp [conclusion,Holds,eval,eval_sub,result,eq]

theorem lengths : Q.premise.length = p ∧ Q.conclusion.length = 1 := by
  simp [premise,conclusion,names]

end Request

/-- The blank none occurs at the saved result and the final output.
    A data blank some i occurs only at its own data coordinate. -/
def sample (h : Nat) (right : Fin p → Tree r) : Names h p → Pattern r (Option (Fin h)) :=
  fun x => match unpack x with
    | .data i => .hole (some i)
    | .saved | .output => .hole none
    | .input j => lift (right j)

theorem sample_iff (right : Fin p → Tree r) (g : Names h p → Tree r) :
    inst (sample h right) g ↔
      (∀ i, g (inputAt h i) = right i) ∧ g (outputAt h p) = g (savedAt h p) := by
  constructor
  · rintro ⟨τ,eq⟩
    constructor
    · intro i; rw [eq]; simp [sample,inputAt]
    · rw [eq,eq]; simp [sample,outputAt,savedAt]
  · rintro ⟨given,same⟩
    refine ⟨withResult (fun i => g (dataAt p i)) (g (savedAt h p)),?_⟩
    intro x
    apply by_coord x
    intro c
    unfold sample
    rw [unpack_pos]
    cases c with
    | data | saved => rfl
    | input i => simp only [eval_lift]; exact given i
    | output => exact same

end JCA.Repeated
