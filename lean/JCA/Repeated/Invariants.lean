import JCA.Repeated.Trees

namespace JCA.Repeated.History
open T

variable {A B C : Type}

def T.All (P : A → Prop) : T A → Prop
  | atom a => P a
  | pair s t => All P s ∧ All P t

def T.fold (f : A → B) (g : B → B → B) : T A → B
  | atom a => f a
  | pair s t => g (fold f g s) (fold f g t)

def T.bind (f : A → T B) := T.fold f pair
def T.map (f : A → B) := T.bind (fun a => atom (f a))

@[simp] theorem T.bind_atom (f : A → T B) (x : A) : (atom x).bind f = f x := rfl
@[simp] theorem T.bind_pair (f : A → T B) (x y : T A) :
    (pair x y).bind f = pair (x.bind f) (y.bind f) := rfl

@[simp] theorem T.map_atom (f : A → B) (x : A) : (atom x).map f = atom (f x) := rfl
@[simp] theorem T.map_pair (f : A → B) (x y : T A) :
    (pair x y).map f = pair (x.map f) (y.map f) := rfl

theorem T.bind_map (f : A → B) (g : B → T C) (t : T A) :
    (t.map f).bind g = t.bind (fun a => g (f a)) := by
  induction t <;> simp_all

theorem T.and {p q : A → Prop} {x : T A} (hp : x.All p) (hq : x.All q) :
    x.All (fun a => p a ∧ q a) := by
  induction x with
  | atom => exact ⟨hp,hq⟩
  | pair _ _ ih jh => exact ⟨ih hp.1 hq.1,jh hp.2 hq.2⟩

theorem T.mono {p q : A → Prop} {x : T A} (hp : x.All p) (f : ∀ a, p a → q a) :
    x.All q := by
  induction x with
  | atom => exact f _ hp
  | pair _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩

theorem T.all_map {p : B → Prop} (f : A → B) (x : T A) (h : ∀ a, p (f a)) :
    (x.map f).All p := by
  induction x with
  | atom => exact h _
  | pair _ _ ih jh => exact ⟨ih,jh⟩

variable {R : Table A} {x y : T A}

theorem Goes.forward (h : Goes R x y) (p : A → Prop)
    (ok : ∀ s t, (s,t) ∈ R → s.All p → t.All p) : x.All p → y.All p := by
  induction h with
  | same => exact id
  | step m => exact ok _ _ m
  | chain _ _ ih jh => exact fun hx => jh (ih hx)
  | both _ _ ih jh => exact fun hx => ⟨ih hx.1,jh hx.2⟩

/-- Labels on the destination restrict which rules could have fired.
    A fold invariant need only respect those rules. -/
theorem Goes.backward (h : Goes R x y) (p : A → Prop) (f : A → B) (g : B → B → B)
    (ok : ∀ s t, (s,t) ∈ R → t.All p → s.All p ∧ s.fold f g = t.fold f g) :
    y.All p → x.All p ∧ x.fold f g = y.fold f g := by
  induction h with
  | same => exact fun h => ⟨h,rfl⟩
  | step m => exact ok _ _ m
  | chain _ _ ih jh =>
    intro hy
    obtain ⟨hz,zy⟩ := jh hy
    obtain ⟨hx,xz⟩ := ih hz
    exact ⟨hx,xz.trans zy⟩
  | both _ _ ih jh =>
    intro hy
    obtain ⟨a,l⟩ := ih hy.1
    obtain ⟨b,r⟩ := jh hy.2
    exact ⟨⟨a,b⟩,by rw [fold,fold,l,r]⟩

def Dead (R : Table A) (x : T A) := ∃ a, x = atom a ∧ ∀ y, (x,y) ∉ R

theorem Dead.stable (d : Dead R x) (h : Goes R x y) : x = y := by
  induction h with
  | same => rfl
  | step m => exact (d.choose_spec.2 _ m).elim
  | chain _ _ ih jh =>
    have same := ih d
    exact same.trans (jh (same ▸ d))
  | both => obtain ⟨_,eq,_⟩ := d; contradiction

def Safe (R : Table A) := ∀ s t u, (pair s t,u) ∈ R → Dead R u

theorem Goes.from_pair (safe : Safe R) {a b : T A} (h : Goes R (pair a b) y) :
    Dead R y ∨ ∃ c d, y = pair c d ∧ Goes R a c ∧ Goes R b d := by
  generalize eq : pair a b = x at h
  induction h generalizing a b with
  | same => exact .inr ⟨_,_,eq.symm,.same _,.same _⟩
  | step m => cases eq; exact .inl (safe _ _ _ m)
  | chain _ m ih jh =>
    rcases ih eq with dead|⟨c,d,rfl,l,r⟩
    · exact .inl (dead.stable m ▸ dead)
    rcases jh (a := c) (b := d) rfl with dead|⟨u,v,e,p,q⟩
    · exact .inl dead
    exact .inr ⟨u,v,e,.chain l p,.chain r q⟩
  | both p q => cases eq; exact .inr ⟨_,_,rfl,p,q⟩

theorem pair_iff (safe : Safe R) {a b c d : T A} :
    Goes R (pair a b) (pair c d) ↔ Goes R a c ∧ Goes R b d := by
  constructor
  · intro h
    rcases h.from_pair safe with ⟨_,eq,_⟩|⟨_,_,eq,l,r⟩
    · contradiction
    cases eq
    exact ⟨l,r⟩
  · exact fun h => .both h.1 h.2

end JCA.Repeated.History
