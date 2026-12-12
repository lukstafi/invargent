import JCA.FixedAlias.Read

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

def mask (b : Bool) : Tag → Tag
  | .bit i => .bit (b && i)
  | .pair i j => .pair (b && i) (b && j)
  | .index n => .index n
  | .data => .data

def scrub (b : Bool) (v : Reading C S) : Reading C S := ⟨mask b v.tag,v.tree⟩

def Rel (b : Bool) (l r : Reading C S) :=
  mask b l.tag = mask b r.tag ∧ Equates (rules P b) l.tree r.tree

theorem port_alias (n : Nat) (x y : Bool) :
    Equates (rules P false) (.leaf (choose P n x y)) (.leaf (choose P n false false)) := by
  unfold choose
  cases P.machine.constants.items[n]? with
  | none => exact .refl _
  | some c =>
    cases x
    · exact .refl _
    · exact .hyp (port y c,test c) ((left_rules P _).mpr ⟨c,y,rfl⟩)

theorem scrub_join (b : Bool) (l r : Reading C S) :
    Rel P b (join P l r) (join P (scrub b l) (scrub b r)) := by
  rcases l with ⟨(_|_|_|_),_⟩ <;> rcases r with ⟨(_|_|_|_),_⟩ <;> cases b <;>
    refine ⟨rfl,?_⟩ <;> first | exact .refl _ | exact port_alias P _ _ _

theorem same (b : Bool) {l r u v : Reading C S}
    (i : l.tag = u.tag) (j : r.tag = v.tag)
    (x : Equates (rules P b) l.tree u.tree) (y : Equates (rules P b) r.tree v.tree) :
    Rel P b (join P l r) (join P u v) := by
  rcases l with ⟨a,_⟩
  rcases u with ⟨c,_⟩
  rcases r with ⟨d,_⟩
  rcases v with ⟨e,_⟩
  change a = c at i
  change d = e at j
  subst c e
  cases a <;> cases d <;> refine ⟨rfl,?_⟩ <;> first | exact .refl _ | exact .fork x y

theorem compatible {b : Bool} {l r u v : Reading C S} (x : Rel P b l u) (y : Rel P b r v) :
    Rel P b (join P l r) (join P u v) := by
  have h := scrub_join P b l r
  have g := scrub_join P b u v
  have k := same P b (l := scrub b l) (r := scrub b r) (u := scrub b u) (v := scrub b v)
    x.1 y.1 x.2 y.2
  exact ⟨h.1.trans (k.1.trans g.1.symm),.trans h.2 (.trans k.2 (.symm g.2))⟩

variable [DecidableEq C] [DecidableEq S]

theorem reflect {b : Bool} {s t : Bin} (h : Equates (table P b) s t) :
    Rel P b (read P s) (read P t) := by
  induction h with
  | refl => exact ⟨rfl,.refl _⟩
  | hyp e h =>
    cases b
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,.refl _⟩
    · obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
      simp only [decode]
      exact ⟨rfl,.hyp e m⟩
  | symm _ ih => exact ⟨ih.1.symm,.symm ih.2⟩
  | trans _ _ l r => exact ⟨l.1.trans r.1,.trans l.2 r.2⟩
  | fork _ _ l r => exact compatible P l r

end JCA.FixedAlias
