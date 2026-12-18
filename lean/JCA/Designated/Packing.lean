import JCA.Branching.Padding
import JCA.Designated.Guard

namespace JCA.Designated.Forbidden
open Pattern Branching

variable {S X Y : Type} {r : S → Nat} (P : Padding r)

def a : Tree r := P.alphabet.base

def f (x y : Tree r) : Tree r :=
  .node P.f fun i => if i.val = 0 then x else if i.val = 1 then y else a P

theorem split_f {x y z t : Tree r} (h : f P x y = f P z t) : x = z ∧ y = t :=
  let e := eq_of_heq (Tree.node.inj h).2
  ⟨congrFun e P.first,congrFun e P.second⟩

theorem smaller (x y : Tree r) : x.nodes < (f P x y).nodes ∧ y.nodes < (f P x y).nodes :=
  let args := fun i : Fin (r P.f) => if i.val = 0 then x else if i.val = 1 then y else a P
  ⟨Tree.smaller (g := P.f) args P.first,Tree.smaller (g := P.f) args P.second⟩

@[simp] theorem eval_null (θ : X → Tree r) : P.null.eval θ = a P := by
  rw [Padding.null,eval,a,Padding.alphabet]
  congr 1; funext i; exact (P.zeroElim i).elim

@[simp] theorem eval_pair (θ : X → Tree r) (x y : Pattern r X) :
    (P.pair x y).eval θ = f P (x.eval θ) (y.eval θ) := by
  rw [Padding.pair,eval,f]
  congr 1; funext i; split
  · rfl
  · split
    · rfl
    · exact eval_null P _

/-- Every ancestor on the way to a payload must vary with the tag. -/
def spine (b : Tree r) : List (Tree r) → Tree r
  | [] => a P
  | x :: xs => f P (f P b x) (spine b xs)

def pack (b : Tree r) (xs : List (Tree r)) := f P b (f P (a P) (spine P b xs))

def guard (x l s v : List (Tree r)) :=
  f P (spine P (a P) x) (f P (spine P (a P) l) (f P (pack P (a P) s) (pack P (a P) v)))

def chain (b : Pattern r X) : List (Pattern r X) → Pattern r X
  | [] => P.null
  | x :: xs => P.pair (P.pair b x) (chain b xs)

def wrap (b : Pattern r X) (xs : List (Pattern r X)) :=
  P.pair b (P.pair P.null (chain P b xs))

def bundle (x l s v : List (Pattern r X)) :=
  P.pair (chain P P.null x) (P.pair (chain P P.null l)
    (P.pair (wrap P P.null s) (wrap P P.null v)))

@[simp] theorem eval_chain (θ : X → Tree r) (b : Pattern r X) (xs) :
    (chain P b xs).eval θ = spine P (b.eval θ) (xs.map (eval θ)) := by
  induction xs <;> simp_all [chain,spine]

@[simp] theorem eval_wrap (θ : X → Tree r) (b : Pattern r X) (xs) :
    (wrap P b xs).eval θ = pack P (b.eval θ) (xs.map (eval θ)) := by simp [wrap,pack]

@[simp] theorem eval_bundle (θ : X → Tree r) (x l s v) :
    (bundle P x l s v).eval θ =
      guard P (x.map (eval θ)) (l.map (eval θ)) (s.map (eval θ)) (v.map (eval θ)) := by
  simp [bundle,guard]

theorem recover_spine {xs ys : List (Tree r)} (h : spine P (a P) xs = spine P (a P) ys) :
    xs = ys := by
  have ne (x y) : a P ≠ f P x y := fun e => P.alphabet.diff (Tree.node.inj e).1
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact (ne _ _ h).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (ne _ _ h.symm).elim
    | cons =>
      obtain ⟨l,r⟩ := split_f P h
      rw [(split_f P l).2,ih r]

theorem recover_guard {x l s v x' l' s' v'}
    (h : guard P x l s v = guard P x' l' s' v') : x = x' ∧ l = l' :=
  ⟨recover_spine P (split_f P h).1,recover_spine P (split_f P (split_f P h).2).1⟩

theorem proper (x l s v) :
    (pack P (a P) s).nodes < (guard P x l s v).nodes ∧
    (pack P (a P) v).nodes < (guard P x l s v).nodes := by
  unfold guard
  have h := smaller P (pack P (a P) s) (pack P (a P) v)
  have k := (smaller P (spine P (a P) l) (f P (pack P (a P) s) (pack P (a P) v))).2
  exact ⟨Nat.lt_trans (Nat.lt_trans h.1 k) (smaller P _ _).2,
    Nat.lt_trans (Nat.lt_trans h.2 k) (smaller P _ _).2⟩

theorem residual {p : Pattern r X} {μ : X → Pattern r X} {x}
    (occ : occurs x p) (h : p.sub μ = p) : μ x = hole x := by
  induction p with
  | hole y => cases (show x = y from occ); exact h
  | node s args ih =>
    obtain ⟨i,hx⟩ := occ
    exact ih i hx (congrFun (eq_of_heq (node.inj h).2) i)

variable {u : X} {ρ : Tree r → X → Tree r}

structure Variation (ρ : Tree r → X → Tree r) (u : X) : Prop where
  tag : ∀ c, ρ c u = c
  fixed : ∀ x, x ≠ u → ∀ c d, ρ c x = ρ d x

variable (varies : Variation ρ u)
include varies P

theorem letter {p : Pattern r X} (e : ∀ c, p.eval (ρ c) = c) : p = hole u := by
  cases p with
  | hole x =>
    by_cases h : x = u
    · rw [h]
    obtain ⟨c,d,ne⟩ := Maximal.different P.alphabet
    exact (ne ((e c).symm.trans ((varies.fixed x h c d).trans (e d)))).elim
  | node g args =>
    obtain ⟨c,bad⟩ := P.alphabet.avoid g
    exact (bad _ (e c).symm).elim

theorem descend {p : Pattern r X} {l t : Tree r → Tree r}
    (e : ∀ c, p.eval (ρ c) = f P (l c) (t c))
    (inj : ∀ c d, f P (l c) (t c) = f P (l d) (t d) → c = d) :
    ∃ args, p = node P.f args ∧ (∀ c, (args P.first).eval (ρ c) = l c) ∧
      (∀ c, (args P.second).eval (ρ c) = t c) := by
  cases p with
  | hole x =>
    by_cases h : x = u
    · subst x
      obtain ⟨c,bad⟩ := P.alphabet.avoid P.f
      exact (bad _ ((varies.tag c).symm.trans (e c))).elim
    obtain ⟨c,d,ne⟩ := Maximal.different P.alphabet
    exact (ne (inj c d ((e c).symm.trans ((varies.fixed x h c d).trans (e d))))).elim
  | node g args =>
    cases (Tree.node.inj (e (a P))).1
    exact ⟨args,rfl,fun c => congrFun (eq_of_heq (Tree.node.inj (e c)).2) P.first,
      fun c => congrFun (eq_of_heq (Tree.node.inj (e c)).2) P.second⟩

theorem exposed {p : Pattern r X} {xs}
    (e : ∀ c, p.eval (ρ c) = pack P c xs) :
    ∃ args, p = node P.f args ∧ args P.first = hole u := by
  obtain ⟨args,h,first,_⟩ := descend P varies (l := id)
    (t := fun c => f P (a P) (spine P c xs)) e (fun _ _ eq => (split_f P eq).1)
  exact ⟨args,h,letter P varies first⟩


/-- Follow the same address on both sides. Only the children on this
    address need be exposed, even when the branching symbol has padding. -/
def Payloads (θ τ : X → Tree r) (p q : Pattern r X) (x y : Tree r) :=
  ∃ b d : Pattern r X, b.eval θ = x ∧ d.eval θ = y ∧ b.eval τ = d.eval τ ∧
    (∀ z, occurs z b → occurs z p) ∧ (∀ z, occurs z d → occurs z q)

omit varies P in
theorem Payloads.up {θ τ : X → Tree r} {g : S} {i : Fin (r g)} {b d : Fin (r g) → Pattern r X}
    {x y} (h : Payloads θ τ (b i) (d i) x y) : Payloads θ τ (node g b) (node g d) x y :=
  let ⟨m,n,l,r,e,s,t⟩ := h
  ⟨m,n,l,r,e,fun z o => ⟨i,s z o⟩,fun z o => ⟨i,t z o⟩⟩

theorem payload {I : Type} {s v : I → Tree r} {i : I} {is : List I}
    {τ : X → Tree r} {p q : Pattern r X}
    (left : ∀ c, p.eval (ρ c) = pack P c (is.map s))
    (right : ∀ c, q.eval (ρ c) = pack P c (is.map v))
    (eq : p.eval τ = q.eval τ) (mem : i ∈ is) :
    Payloads (ρ (a P)) τ p q (s i) (v i) := by
  obtain ⟨b,rfl,_,l⟩ := descend P varies (l := id)
    (t := fun c => f P (a P) (spine P c (is.map s))) left (fun _ _ e => (split_f P e).1)
  obtain ⟨d,rfl,_,h⟩ := descend P varies (l := id)
    (t := fun c => f P (a P) (spine P c (is.map v))) right (fun _ _ e => (split_f P e).1)
  apply Payloads.up (i := P.second)
  have spine_inj (w : I → Tree r) (js : List I) (m : i ∈ js) (c e)
      (same : spine P c (js.map w) = spine P e (js.map w)) : c = e := by
    cases js with
    | nil => contradiction
    | cons => exact (split_f P (split_f P same).1).1
  have aux (js : List I) (m : i ∈ js) (x y : Pattern r X)
      (lx : ∀ c, x.eval (ρ c) = spine P c (js.map s))
      (ly : ∀ c, y.eval (ρ c) = spine P c (js.map v))
      (same : x.eval τ = y.eval τ) : Payloads (ρ (a P)) τ x y (s i) (v i) := by
    induction js generalizing x y with
    | nil => contradiction
    | cons j js ih =>
      obtain ⟨u,rfl,lu,ru⟩ := descend P varies (l := fun c => f P c (s j))
        (t := fun c => spine P c (js.map s)) lx (spine_inj s _ m)
      obtain ⟨w,rfl,lw,rw⟩ := descend P varies (l := fun c => f P c (v j))
        (t := fun c => spine P c (js.map v)) ly (spine_inj v _ m)
      have both (k) : (u k).eval τ = (w k).eval τ := congrFun (eq_of_heq (Tree.node.inj same).2) k
      rcases List.mem_cons.mp m with rfl|rest
      · apply Payloads.up (i := P.first)
        have first := both P.first
        obtain ⟨u',eu,_,su⟩ := descend P varies (l := id) (t := fun _ => s i) lu
          (fun _ _ e => (split_f P e).1)
        obtain ⟨w',ew,_,sw⟩ := descend P varies (l := id) (t := fun _ => v i) lw
          (fun _ _ e => (split_f P e).1)
        rw [eu,ew] at first ⊢
        exact Payloads.up (i := P.second) ⟨_,_,su _,sw _,
          congrFun (eq_of_heq (Tree.node.inj first).2) P.second,fun _ o => o,fun _ o => o⟩
      · exact Payloads.up (ih rest _ _ ru rw (both P.second))
  have z : (b P.second).eval τ = (d P.second).eval τ :=
    congrFun (eq_of_heq (Tree.node.inj eq).2) P.second
  obtain ⟨u,eu,_,lu⟩ := descend P varies (l := fun _ => a P)
    (t := fun c => spine P c (is.map s)) l (fun c e z => spine_inj s is mem c e (split_f P z).2)
  obtain ⟨w,ew,_,lw⟩ := descend P varies (l := fun _ => a P)
    (t := fun c => spine P c (is.map v)) h (fun c e z => spine_inj v is mem c e (split_f P z).2)
  rw [eu,ew] at z ⊢
  exact Payloads.up (aux is mem _ _ lu lw (congrFun (eq_of_heq (Tree.node.inj z).2) P.second))

end JCA.Designated.Forbidden
