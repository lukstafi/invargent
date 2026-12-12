import JCA.Repeated.StackCheck

namespace JCA.Repeated.Stacks
open History History.T

variable {Q A : Type}

def pack (l : List A) (z : T (Letter Q A)) : T (Letter Q A) :=
  l.foldr (fun a t => pair (atom (.sym a)) t) z

def tape (l : List A) : T (Letter Q A) := pack l.reverse (atom .last)

theorem pack_inj {s t : List A} (e : pack (Q := Q) s (atom .last) = pack t (atom .last)) :
    s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [pack]
  | cons a s ih =>
    cases t with
    | nil => contradiction
    | cons b t =>
      obtain ⟨x,y⟩ := T.pair.inj e
      rw [ih y,Letter.sym.inj (T.atom.inj x)]

theorem tape_inj {s t : List A} (e : tape (Q := Q) s = tape t) : s = t := by
  simpa using congrArg List.reverse (pack_inj e)

def visible (v : Frame Q A) : T (Letter Q A) :=
  pair (pair (pair (pair (pair (atom (.control v.pc)) (tape v.v.l))
    (tape v.v.r)) (tape v.v.x)) (tape v.v.y)) (tape v.v.k)

theorem visible_inj {v w : Frame Q A} (h : visible v = visible w) : v = w := by
  rcases v with ⟨q,l,r,x,y,k⟩
  rcases w with ⟨q',l',r',x',y',k'⟩
  simp only [visible,T.pair.injEq,T.atom.injEq,Letter.control.injEq] at h
  obtain ⟨⟨⟨⟨⟨rfl,a⟩,b⟩,c⟩,d⟩,f⟩ := h
  rw [tape_inj a,tape_inj b,tape_inj c,tape_inj d,tape_inj f]

def strip (e : Event Q A) (f : Field) (xs : Stack A) : T (Glyph Q A) :=
  xs.reverse.foldr (fun a t => pair (atom (.sym a)) t) (atom (.tip e f))

def record (e : Event Q A) (t : Store A) : T (Glyph Q A) :=
  pair (pair (pair (pair (pair (atom (.control e)) (strip e .l t.l))
    (strip e .r t.r)) (strip e .x t.x)) (strip e .y t.y)) (strip e .k t.k)

namespace Engine
variable (E : Engine Q A)

def side (i : Bool) (e : Event Q A) := if i then E.apply e else first e

def image (i : Bool) : Glyph Q A → T (Letter Q A)
  | .last => if i then atom .last else pair (visible E.stop) (atom .last)
  | .sym a => atom (.sym a)
  | .control e => atom (.control (E.side i e).pc)
  | .tip e f => tape (get (E.side i e).v f)

theorem read_strip (i : Bool) (e : Event Q A) (f : Field) (xs : Stack A) :
    (strip e f xs).bind (E.image i) = tape (get (E.side i e).v f ++ xs) := by
  simp only [strip,tape,pack,List.reverse_append,List.foldr_append]
  generalize xs.reverse = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,List.foldr_cons,bind_pair,ih]; rfl

theorem read_record (i : Bool) (e : Event Q A) (t : Store A) :
    (record e t).bind (E.image i) = visible (extend (E.side i e) t) := by
  simp only [record,bind_pair,read_strip]
  rfl

variable [DecidableEq Q] [DecidableEq A]

def diagram : Diagram (Glyph Q A) (Letter Q A) (State Q A) := ⟨leaf,combine,.list,E.image⟩

end Engine

variable [DecidableEq Q] [DecidableEq A]
abbrev parse (t : T (Glyph Q A)) := t.fold leaf combine

theorem strip_ok {e : Event Q A} {f : Field} {xs : List A} (ok : Fits (get e.2 f) xs) :
    parse (strip e f xs) = .column e f := by
  cases h : get e.2 f with
  | none => rw [ok h]; rfl
  | some a =>
    unfold strip
    generalize xs.reverse = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold parse at *
      rw [List.foldr_cons,T.fold,ih,T.fold,leaf,combine,h]
      rfl

theorem record_ok {e : Event Q A} {t : Store A} (ok : Agrees e t) :
    parse (record e t) = .move := by
  obtain ⟨l,r,x,y,k⟩ := ok
  have h (f) (xs) (h : Fits (get e.2 f) xs) := strip_ok (e := e) (f := f) h
  have a := h .l t.l l
  have b := h .r t.r r
  have c := h .x t.x x
  have d := h .y t.y y
  have g := h .k t.k k
  unfold parse at *
  simp only [record,T.fold,a,b,c,d,g,leaf,combine,if_pos,advance]

namespace Engine
variable (E : Engine Q A)

theorem forward {v : Frame Q A} (run : E.Runs v) : E.diagram.Shift (visible v) := by
  induction run with
  | done => exact ⟨atom .last,rfl,rfl⟩
  | @more v _ ih =>
    obtain ⟨t,ok,eq⟩ := ih
    let x := record (heads v) (tails v)
    refine ⟨pair x t,?_,?_⟩
    · change combine (parse x) (parse t) = .list
      rw [show parse x = .move from record_ok (agrees v),show parse t = .list from ok]
      rfl
    · simp only [x,diagram,bind_pair,read_record] at eq ⊢
      rw [eq,show E.side false (heads v) = first (heads v) from rfl,first_view]
      rfl

end Engine
end JCA.Repeated.Stacks
