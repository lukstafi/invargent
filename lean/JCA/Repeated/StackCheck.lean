import JCA.Repeated.Stacks
import JCA.Chains.Compile

namespace JCA.Repeated.Stacks
open History Binary

variable {Q A : Type}

inductive Glyph (Q A : Type) where
  | last
  | sym (a : A)
  | tip (e : Event Q A) (f : Field)
  | control (e : Event Q A)
  deriving DecidableEq

inductive Phase where
  | wantL | wantR | wantX | wantY | wantK
  deriving DecidableEq

inductive State (Q A : Type) where
  | list
  | sym
  | column (e : Event Q A) (f : Field)
  | expect (e : Event Q A) (p : Phase)
  | move
  | bad
  deriving DecidableEq

inductive Letter (Q A : Type) where
  | last
  | sym (a : A)
  | control (q : Q)
  deriving DecidableEq

def fields : Cover Field := ⟨[.l,.r,.x,.y,.k],fun f => by cases f <;> simp⟩
def phases : Cover Phase := ⟨[.wantL,.wantR,.wantX,.wantY,.wantK],fun p => by cases p <;> simp⟩

def stores (as : Cover A) : Cover (Five A) where
  items := as.items.flatMap fun l => as.items.flatMap fun r =>
    as.items.flatMap fun x => as.items.flatMap fun y => as.items.map fun k =>
      ⟨l,r,x,y,k⟩
  complete := by rintro ⟨l,r,x,y,k⟩; simp [List.mem_flatMap,as.complete]

variable (qs : Cover Q) (as : Cover A)

def events : Cover (Event Q A) := Chains.System.pairs qs (stores (alphabet as))

def glyphs : Cover (Glyph Q A) where
  items := [.last] ++ as.items.map .sym ++ (events qs as).items.map .control ++
    (events qs as).items.flatMap fun e => fields.items.map (.tip e)
  complete g := by cases g <;> simp [List.mem_flatMap,fields.complete,as.complete,(events qs as).complete]

def states : Cover (State Q A) where
  items := [.list,.sym,.move,.bad] ++
    (events qs as).items.flatMap fun e => fields.items.map (.column e) ++ phases.items.map (.expect e)
  complete v := by
    cases v <;> simp [List.mem_flatMap,fields.complete,phases.complete,(events qs as).complete]

def letters : Cover (Letter Q A) where
  items := [.last] ++ as.items.map .sym ++ qs.items.map .control
  complete x := by cases x <;> simp [qs.complete,as.complete]

def leaf : Glyph Q A → State Q A
  | .sym _ => .sym
  | .last => .list
  | .tip e f => .column e f
  | .control e => .expect e .wantL

def advance (e : Event Q A) : Phase → Field → State Q A
  | .wantL,.l => .expect e .wantR
  | .wantR,.r => .expect e .wantX
  | .wantX,.x => .expect e .wantY
  | .wantY,.y => .expect e .wantK
  | .wantK,.k => .move
  | _,_ => .bad

variable [DecidableEq Q] [DecidableEq A]

def combine : State Q A → State Q A → State Q A
  | .sym, .column e f =>
    if (get e.2 f).isSome then .column e f else .bad
  | .expect e p, .column d f => if e = d then advance e p f else .bad
  | .move,.list => .list
  | _,_ => .bad

end JCA.Repeated.Stacks
