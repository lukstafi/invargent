import JCA.Repeated.Equations

namespace JCA.Repeated.Rigid
open Chains Binary History

inductive Sym (A B U : Type) where
  | raw (a : A)
  | seen (b : B)
  | chk (u : U)
  deriving DecidableEq

open Sym
variable {A B U : Type} (D : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U)

def constants : Cover (Sym A B U) where
  items := as.items.map raw ++ bs.items.map seen ++ us.items.map chk
  complete s := by cases s <;> simp [as.complete,bs.complete,us.complete]

def reduce : List (Hyp (Sym A B U)) :=
  as.items.map (fun x => (.leaf (raw x),.leaf (chk (D.leaf x)))) ++
  us.items.flatMap (fun p => us.items.map fun q =>
    (.fork (.leaf (chk p)) (.leaf (chk q)),.leaf (chk (D.node p q))))

def readState : Sym A B U → U
  | .raw a => D.leaf a
  | .seen _ => D.good
  | .chk u => u

theorem recognizes (t : T A) :
    Equates (reduce D as us) (data raw t) (.leaf (chk D.good)) ↔
      t.fold D.leaf D.node = D.good := by
  constructor
  · intro eq
    have valid : ∀ e ∈ reduce D as us,
        fold (readState D) D.node e.1 = fold (readState D) D.node e.2 := by
      simp only [reduce,List.forall_mem_append,List.forall_mem_map,List.mem_flatMap,
        List.mem_map,fold,readState]
      constructor
      · intro e h; obtain ⟨x,_,rfl⟩ := h; rfl
      · intro e h; obtain ⟨x,_,y,_,rfl⟩ := h; rfl
    have same := invariant _ _ valid eq
    rw [on_data] at same
    exact same
  · intro eq
    rw [← eq]
    clear eq
    induction t with
    | atom a =>
      exact .hyp (.leaf (raw a),.leaf (chk (D.leaf a)))
        (List.mem_append_left _ (List.mem_map.mpr ⟨a,as.complete a,rfl⟩))
    | pair l r ih jh =>
      let p := l.fold D.leaf D.node
      let q := r.fold D.leaf D.node
      exact .trans (.fork ih jh)
        (.hyp (.fork (.leaf (chk p)) (.leaf (chk q)),.leaf (chk (D.node p q)))
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,us.complete p,
            List.mem_map.mpr ⟨q,us.complete q,rfl⟩⟩)))

def display (i : Bool) : List (Hyp (Sym A B U)) :=
  as.items.map (fun x => (.leaf (raw x),data seen (D.image i x)))

def image (b : B) (i : Bool) : Sym A B U → T B
  | .raw a => D.image i a
  | .seen z => .atom z
  | .chk _ => .atom b

theorem display_data (b : B) (i : Bool) (t : T B) :
    fold (image D b i) T.pair (data seen t) = t := by
  induction t <;> simp_all [fold,image,data]

theorem shows (b : B) (i : Bool) {x y : Data (Sym A B U)}
    (eq : Equates (display D as i) x y) :
    fold (image D b i) T.pair x = fold (image D b i) T.pair y := by
  refine invariant _ _ ?_ eq
  intro e m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact (display_data D b i _).symm

theorem displayed (i : Bool) (t : T A) : Equates (display D as i)
    (data raw t) (data seen (t.bind (D.image i))) := by
  induction t with
  | atom a =>
    exact .hyp (.leaf (raw a),data seen (D.image i a)) (List.mem_map.mpr ⟨a,as.complete a,rfl⟩)
  | pair _ _ ih jh => exact .fork ih jh

end JCA.Repeated.Rigid
