import JCA.Stacks.Action

namespace JCA.Stacks
open Block

/-- The command index isolates private states even when a program
    has several outgoing commands at the same control state. -/
inductive State (Q : Type) (n b : Nat)
  | main (q : Q)
  | inside (i : Fin n) (p : Phase b)
  deriving DecidableEq, Repr

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

abbrev Control := State Q M.length c.base

def phases (b : Nat) : Binary.Cover (Phase b) where
  items := [.drain,.scale] ++ (List.finRange (b+1)).map .pump ++ (List.finRange (b+1)).map .add
  complete p := by
    have h (i : Fin (b+1)) : i ∈ List.finRange (b+1) :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    cases p with
    | drain | scale => simp
    | pump i =>
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,h i,rfl⟩))
    | add i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,h i,rfl⟩)

def states (qs : Binary.Cover Q) : Binary.Cover (Control c M) where
  items := qs.items.map .main ++ (List.finRange M.length).flatMap fun i =>
    (phases c.base).items.map (.inside i)
  complete s := by
    cases s with
    | main q => exact List.mem_append_left _ (List.mem_map.mpr ⟨q,qs.complete _,rfl⟩)
    | inside i p =>
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,by simp [List.finRange],?_⟩)
      exact List.mem_map.mpr ⟨p,(phases c.base).complete p,rfl⟩

def encode (x : Config Q A) : Counter.Config (Control c M) :=
  ⟨.main x.state,c.pack x.left,c.pack x.right,0⟩

theorem encode_inj {x y : Config Q A} (h : encode c M x = encode c M y) : x = y := by
  cases x
  cases y
  simp only [encode,Counter.Config.mk.injEq,State.main.injEq,Config.mk.injEq] at h ⊢
  exact ⟨h.1,c.injective h.2.1,c.injective h.2.2.1⟩

namespace Orient
variable {S T : Type}

/-- Register A acts on the selected stack. Register B holds the other
    code through the entire block. Register C is temporary storage. -/
def pose (side : Bool) (q : S) (a b t : Nat) : Counter.Config S :=
  ⟨q,if side then b else a,if side then a else b,t⟩

def wire (side : Bool) (q r : S) (a b t : Counter.Move) : Counter.Edge S :=
  ⟨q,r,if side then b else a,if side then a else b,t⟩

def place (side : Bool) (f : S → T) (x : Counter.Config S) :=
  pose side (f x.state) x.a x.b x.c

def rename (side : Bool) (f : S → T) (e : Counter.Edge S) :=
  wire side (f e.src) (f e.tgt) e.a e.b e.c

theorem step (side : Bool) (f : S → T) {e : Counter.Edge S} {x y}
    (h : e.Step x y) : (rename side f e).Step (place side f x) (place side f y) := by
  obtain ⟨src,tgt,a,b,t⟩ := h
  cases side
  · exact ⟨congrArg f src,congrArg f tgt,a,b,t⟩
  · exact ⟨congrArg f src,congrArg f tgt,b,a,t⟩

theorem perform {side : Bool} {q r : S} {a b t : Counter.Move} {i j k u v w : Nat}
    (left : a.Step i u) (right : b.Step j v) (tmp : t.Step k w) :
    (wire side q r a b t).Step (pose side q i j k) (pose side r u v w) := by
  cases side
  · exact ⟨rfl,rfl,left,right,tmp⟩
  · exact ⟨rfl,rfl,right,left,tmp⟩

theorem recover {side : Bool} {q r : S} {a b t : Counter.Move} {x y}
    (h : (wire side q r a b t).Step x y) :
    ∃ i j k u v w, x = pose side q i j k ∧ y = pose side r u v w ∧
      a.Step i u ∧ b.Step j v ∧ t.Step k w := by
  obtain ⟨s,m,n,l⟩ := x
  obtain ⟨s',m',n',l'⟩ := y
  obtain ⟨e,d,left,right,tmp⟩ := h
  change s = q at e
  change s' = r at d
  subst s s'
  cases side
  · exact ⟨m,n,l,m',n',l',rfl,rfl,left,right,tmp⟩
  · exact ⟨n,m,l,n',m',l',rfl,rfl,right,left,tmp⟩

theorem oriented (side : Bool) (q : Q) (xs ys : List A) :
    encode c M (atSide side q xs ys) =
      pose side (.main q) (c.pack xs) (c.pack ys) 0 := by cases side <;> rfl

end Orient
end JCA.Stacks
