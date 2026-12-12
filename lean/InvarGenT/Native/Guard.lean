import InvarGenT.Native.Loading
import InvarGenT.Native.Double
import InvarGenT.Controls

namespace InvarGenT.Native.Guard
open Runtime Formula Controls

def seed := Ty.data 0 [] []

def pick : Ctor where
  arity := 1
  Public := Unit
  Hidden := Int
  result _ := seed
  datatype _ := ⟨_,_,_,rfl⟩
  guard _ n := n ≤ 0
  field _ n _ := .int n

def sum := Expr.add (.var 0) (.var 0)
def make := Expr.ctor pick (fun _ => sum)
def pack := single (.bind 0) 0 Fin.elim0 Fin.elim0 make

def scheme (dom : Int → Prop) : Scheme :=
  fun t => ∃ n, dom n ∧ t = .arr (.int n) seed

def singleton (u : Ty) : Scheme := fun t => t = u

/-- The core names are 0 for n, 1 for pack and 2 for seed. -/
def packItem (dom : Int → Prop) :=
  Item.define (.bind 1) (scheme dom) pack [(1, scheme dom)]

def instanceOf (n : Int) := Expr.app (.var 1) (.lit n)

def seedItem (n : Int) :=
  Item.define (.bind 2) (singleton seed) (instanceOf n) [(2, singleton seed)]

def pattern : Fin 2 → Pat := fun i =>
  if i = 0 then .ctor pick (fun _ => .bind 0) else .wild

def count : Fin 2 → Nat := fun i => if i = 0 then 1 else 0

def left : (i : Fin 2) → Fin (count i) → Expr := fun _ _ => .lit 1
def right : (i : Fin 2) → Fin (count i) → Expr := fun _ _ => .var 0
def body : Fin 2 → Expr := fun i => if i = 0 then .reject else .lit 0

def branches := Expr.abs pattern count left right body
def answer := Expr.app branches (.var 2)
def answerItem := Item.define .wild (singleton (.int 0)) answer []
def program (dom : Int → Prop) (n : Int) := [packItem dom, seedItem n, answerItem]

variable {s : Config} {n : Int} {dom : Int → Prop}

theorem pack_iff :
    Typed plain true empty (s.shadow pack) (.arr (.int n) seed) ↔
    n ≤ 0 ∧ (s.static = true → Fits s.w (n+n)) := by
  constructor
  · intro h
    cases h with
    | abs arms =>
      cases arms 0 with
      | arm _ go =>
        cases go _ (.bind 0 (.int n)) (fun _ => ⟨trivial,fun _ _ => trivial⟩) with
        | guards _ _ _ _ used =>
          cases used (fun i => Fin.elim0 i) with
          | ctor _ k nonpos fields =>
            obtain ⟨_,_,eq,bound,l,r⟩ := Config.add_iff.mp (fields ⟨0,by decide⟩)
            cases l with
            | var lx =>
              cases r with
              | var rx =>
                simp only [Env.extend,List.lookup_cons,beq_self_eq_true,if_true,Ty.int.injEq] at lx rx
                simp [pick,lx,rx] at eq nonpos bound
                exact ⟨by omega,bound⟩
  · rintro ⟨nonpos,bound⟩
    apply Judgment.abs
    intro i
    refine .arm (.inr (.bind 0 _)) ?_
    intro Δ bind _
    cases bind
    refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro _
    exact .ctor (k := pick) () (n+n) (by change n+n ≤ 0; omega)
      (fun _ => Config.add_iff.mpr ⟨n,n,rfl,bound,.var rfl,.var rfl⟩)

theorem pack_item_iff :
    Item.OK plain empty (s.item (packItem dom)) ↔
      (∃ n, dom n) ∧ ∀ n, dom n → n ≤ 0 ∧ (s.static = true → Fits s.w (n+n)) := by
  constructor
  · intro ok
    cases ok with
    | define _ sat _ typed _ =>
      obtain ⟨_,n,m,_⟩ := sat
      exact ⟨⟨n,m⟩, fun i hi => pack_iff.mp (typed _ ⟨i,hi,rfl⟩)⟩
  · rintro ⟨⟨k,hk⟩,h⟩
    refine .define (.inl trivial) ⟨_,k,hk,rfl⟩ (fun _ _ => .bind _ _) ?_ ?_
    · rintro _ ⟨i,hi,rfl⟩
      exact pack_iff.mpr (h i hi)
    · intro a mem
      obtain rfl := List.mem_singleton.mp mem
      exact (variable_publication ..).mpr fun _ hi => hi

end InvarGenT.Native.Guard

namespace InvarGenT.Native.Guard
open Runtime Formula Controls

private theorem bind_eq {x t Δ} (b : Pat.Binds (.bind x) t Δ) : Δ = [(x,t)] := by
  cases b
  rfl

private theorem extract {Δ} (b : Pat.Binds (pattern 0) seed Δ) :
    ∃ n : Int, n ≤ 0 ∧ Δ = [(0,.int n)] := by
  cases b with
  | ctor _ k fields guard args =>
    change @LE.le Int _ k 0 at guard
    have bind : Pat.Binds (.bind 0) (.int k) (fields ⟨0,by decide⟩) := args _
    have eq : fields ⟨0,by decide⟩ = [(0, Ty.int k)] := bind_eq bind
    refine ⟨k,guard,?_⟩
    change (fields ⟨0,by decide⟩ ++ []) = _
    rw [eq,List.append_nil]

theorem match_typed (Γ : Env) (s : Config) :
    Typed plain false Γ (s.shadow branches) (.arr seed (.int 0)) := by
  apply Judgment.abs
  intro i
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl | rfl
  · refine .arm (.inl rfl) ?_
    intro Δ bind _
    obtain ⟨n,nonpos,rfl⟩ := extract bind
    refine .guards (fun _ => 1) (fun _ => n) (fun _ => .lit _) (fun _ => .var rfl) ?_
    intro passed
    have : 1 ≤ n := passed ⟨0,by decide⟩
    omega
  · refine .arm (.inr (.wild _)) ?_
    intro Δ _ _
    exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun _ => .lit 0)

def afterPack (dom : Int → Prop) := (packItem dom).extend empty
def afterSeed (dom : Int → Prop) (n : Int) := (seedItem n).extend (afterPack dom)

private theorem single_mono (u : Ty) : Monomorphic (singleton u) :=
  fun _ _ x y => Eq.trans x (Eq.symm y)

theorem seed_ok {dom : Int → Prop} {n : Int} (s : Config) (hn : dom n) :
    Item.OK plain (afterPack dom) (s.item (seedItem n)) := by
  refine .define (.inr ⟨single_mono _,?_⟩) ⟨_,rfl⟩ (fun _ _ => .bind _ _) ?_ ?_
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact single_mono _
  · intro t ht
    change t = seed at ht
    subst t
    exact .app (s := .int n) (.var ⟨n,hn,rfl⟩) (.lit n)
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact (variable_publication ..).mpr fun _ h => h

theorem answer_ok (dom : Int → Prop) (n : Int) (s : Config) :
    Item.OK plain (afterSeed dom n) (s.item answerItem) := by
  refine .define (.inr ⟨single_mono _,by simp⟩) ⟨_,rfl⟩ (fun _ _ => .wild _) ?_ (by simp)
  intro t ht
  change t = Ty.int 0 at ht
  subst t
  exact .app (match_typed _ _) (.var rfl)

theorem checked {dom : Int → Prop} {n : Int} (s : Config) (hn : dom n)
    (ok : ∀ i, dom i → i ≤ 0 ∧ (s.static = true → Fits s.w (i+i))) :
    Checked Valid plain empty ((program dom n).map s.item) := by
  refine ⟨Or.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr
    (pack_item_iff.mpr ⟨⟨n,hn⟩,ok⟩))), ?_⟩
  simp only [program,List.map_cons,List.map_nil,Checked,Config.item_env]
  exact ⟨Or.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr (seed_ok s hn))),
    Or.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr (answer_ok dom n s))), trivial⟩

end InvarGenT.Native.Guard

namespace InvarGenT.Native.Guard
open Controls Formula

def nonpos (n : Int) := n ≤ 0
def limited (w : Nat) (n : Int) := -(2^w) ≤ n ∧ n ≤ 0

/-- This is the scheme in guard.gadt. -/
theorem accepted {n : Int} (h : n ≤ 0) :
    Checked Valid plain empty (program nonpos n) := by
  simpa only [Config.no_items] using
    checked (dom := nonpos) ⟨62,false⟩ h (fun _ hi => ⟨hi,by simp⟩)

/-- Exact weakest domain for the bounded pack obligation among
    inhabited contracts, including arbitrary non-interval domains. -/
theorem bound_iff {w : Nat} {dom : Int → Prop} (inhabited : ∃ n, dom n) :
    Item.OK plain empty ((Config.mk (w+1) true).item (packItem dom)) ↔
      ∀ i, dom i → limited w i := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  rw [pack_item_iff]
  simp only [inhabited, true_and, double_fits, limited, forall_const]
  constructor
  · intro h i hi
    exact ⟨(h i hi).2.1,(h i hi).1⟩
  · intro h i hi
    obtain ⟨lo,hi⟩ := h i hi
    exact ⟨hi,lo,by omega⟩

theorem unrestricted_refused {w : Nat} :
    ¬ Item.OK plain empty ((Config.mk (w+1) true).item (packItem nonpos)) := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  rw [bound_iff (dom := nonpos) ⟨0,Int.le_refl _⟩]
  intro ok
  have lo := (ok (-(2^w)-1) (by unfold nonpos; omega)).1
  omega

theorem protected_accepts {w : Nat} {n : Int} (h : limited w n) :
    Checked Valid plain empty ((program (limited w) n).map (Config.mk (w+1) true).item) := by
  apply checked _ h
  intro i hi
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  exact ⟨hi.2,fun _ => (double_fits ..).mpr ⟨hi.1,Int.lt_of_le_of_lt hi.2 p⟩⟩

end InvarGenT.Native.Guard
