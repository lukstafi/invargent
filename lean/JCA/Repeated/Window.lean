import JCA.Repeated.StackRead
import JCA.Turing.Window

/- Feed a two-way Turing tape directly to the same shifted-history
   checker. The left and right windows occupy the first two stacks.
   When the Turing control halts the engine drains both windows. -/
namespace JCA.Repeated.TapeMachine
open JCA.Repeated.Stacks
open JCA.Turing (Window)

variable {Q A : Type} (M : Turing.Machine Q A)

def live (x : Window Q A) : Frame (Option Q) A :=
  ⟨some x.state,x.left,x.right,[],[],[]⟩

def drain (l r : List A) : Frame (Option Q) A := ⟨none,l,r,[],[],[]⟩

def dispatch : Event (Option Q) A → Frame (Option Q) A
  | (none,_) => drain [] []
  | (some q,h) =>
    match M.next q (h.r.getD M.blank) with
    | none => drain h.l.toList h.r.toList
    | some (p,a,.left) => ⟨some p,[],[h.l.getD M.blank,a],[],[],[]⟩
    | some (p,a,.stay) => ⟨some p,h.l.toList,[a],[],[],[]⟩
    | some (p,a,.right) => ⟨some p,a :: h.l.toList,[],[],[],[]⟩

def engine : Engine (Option Q) A := ⟨dispatch M,drain [] []⟩

theorem restored (l : List A) : l.head?.toList ++ l.tail = l := by cases l <;> rfl

theorem cleanup (l r : List A) : (engine M).Runs (drain l r) := by
  induction l generalizing r with
  | nil =>
    induction r with
    | nil => exact .done
    | cons a r ih => exact .more ih
  | cons a l ih => exact .more (ih r.tail)

theorem read (x : Window Q A) :
    Window.read M x = M.next x.state (x.right.head?.getD M.blank) := by
  simp [Window.read,Window.top,Window.cell,List.head?_eq_getElem?]

theorem halt {x : Window Q A} (h : Window.read M x = none) :
    (engine M).step (live x) = drain x.left x.right := by
  rw [read] at h
  simp [engine,Engine.step,heads,tails,extend,live,Five.map,dispatch,h,drain,restored]

theorem execute {x : Window Q A} {q a d} (h : Window.read M x = some (q,a,d)) :
    (engine M).step (live x) = live (x.move M.blank q a d) := by
  rw [read] at h
  cases d <;> simp [engine,Engine.step,heads,tails,extend,live,Five.map,dispatch,h,restored,
    Window.move,Window.top,Window.cell,← List.head?_eq_getElem?]

theorem runs (x : Window Q A) : (engine M).Runs (live x) ↔ Window.Finishes M x := by
  constructor
  · intro h
    generalize eq : live x = v at h
    induction h generalizing x with
    | done => simp [live,engine,drain] at eq
    | more _ ih =>
      cases action : Window.read M x with
      | none => exact .halt action
      | some cmd =>
        obtain ⟨q,a,d⟩ := cmd
        exact .step action (ih _ (by rw [← eq,execute M action]))
  · intro h
    induction h with
    | halt no => exact .more (by rw [halt M no]; exact cleanup M _ _)
    | step yes _ ih => exact .more (by rw [execute M yes]; exact ih)

def start (w : List A) := visible (live (Window.initial M w))

theorem shift [DecidableEq Q] [DecidableEq A] (w : List A) :
    (engine M).diagram.Shift (start M w) ↔ M.Halts w :=
  ((engine M).shift _).trans ((runs M _).trans (Window.input_iff _ _))

end JCA.Repeated.TapeMachine
