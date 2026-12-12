import InvarGenT.Progress.Screen

namespace InvarGenT.Progress.Screen
open Indexed View

theorem term_complete {Γ ρ e m} (h : Computes (ground ρ Γ) e m) :
    ∃ t, term Γ e = some t ∧ val ρ t = m := by
  induction h with
  | lit m => exact ⟨_,rfl,rfl⟩
  | @var x m lookup =>
    rw [lookup_ground] at lookup
    cases hit : Γ.lookup x with
    | none => rw [hit] at lookup; contradiction
    | some t =>
      rw [hit] at lookup
      cases t <;> cases lookup
      rename_i n
      exact ⟨n,by simp [term,hit],rfl⟩
  | add _ _ l r =>
    obtain ⟨a,l,rfl⟩ := l
    obtain ⟨b,r,rfl⟩ := r
    exact ⟨.app Op.add a b,by simp [term,l,r],rfl⟩
  | scale k _ ih =>
    obtain ⟨a,h,rfl⟩ := ih
    exact ⟨.app Op.mul (.lit k) a,by simp [term,h],rfl⟩

theorem recover {Γ ρ m} {l r : Fin m → Expr}
    (yes : ∀ j, Matrix.trueAt (ground ρ Γ) (l j) (r j)) :
    ∃ row, comparisons Γ l r = some row ∧ trueRow ρ row := by
  induction m with
  | zero => exact ⟨[],rfl,by simp [trueRow]⟩
  | succ m ih =>
    obtain ⟨x,y,le,re,h⟩ := yes 0
    obtain ⟨a,eq,rfl⟩ := term_complete le
    obtain ⟨b,eq',rfl⟩ := term_complete re
    obtain ⟨xs,tail,hh⟩ := ih (l := fun i => l i.succ) (r := fun i => r i.succ)
      fun i => yes i.succ
    refine ⟨(a,b)::xs,by simp [comparisons,eq,eq',tail],?_⟩
    rw [trueRow,List.forall_mem_cons]
    exact ⟨h,hh⟩

def recognizes (d : Decl) : Arm → Prop
  | .unpack c _ => c.ctor = d.ctor → c = d
  | _ => True

theorem same_ctor {k j : Ctor} {ps t fields Δ}
    (cap : Capture (.ctor k ps) (.block t j fields) Δ) : k = j := by cases cap; rfl

theorem bound_fields {d : Decl} {ys : Fin d.arity → Name} {ρ Δ}
    (cap : Capture (d.pattern ys) (sketch d ρ) Δ) :
    Δ = ground ρ (d.bind ys) := by
  unfold sketch Decl.pattern at cap
  cases cap with
  | @block _ _ _ _ parts fields =>
    rw [Decl.read_fields]
    congr 1
    funext i
    have hit := fields i
    generalize parts i = out at hit ⊢
    cases hit
    rfl

theorem forget_data {x tag n e m}
    (h : Computes [(x,.data tag [] [n])] e m) : Computes [] e m := by
  induction h with
  | lit => exact .lit _
  | var eq =>
    simp only [List.lookup] at eq
    split at eq <;> cases eq
  | add _ _ l r => exact .add l r
  | scale _ _ ih => exact .scale _ ih

theorem reverse_locate {d arm Δ ρ} (recognized : recognizes d arm)
    (cap : Capture arm.erase (sketch d ρ) Δ) :
    ∃ Γ, (Head.block d).locals arm = some Γ ∧
      ∀ e m, Computes Δ e m → Computes (ground ρ Γ) e m := by
  cases arm with
  | wild => cases cap; exact ⟨_,rfl,fun _ _ => id⟩
  | bind x => cases cap; exact ⟨[],rfl,fun _ _ => forget_data⟩
  | unpack c ys =>
    have eq : c = d := recognized (same_ctor cap)
    subst c
    rw [bound_fields cap]
    exact ⟨_,by simp [Head.locals,same],fun _ _ => id⟩

theorem Cases.recover_row {c : Cases} {d ρ}
    (named : ∀ i, recognizes d (c.arms i)) (yes : c.matrix.accepts (sketch d ρ)) :
    ∃ i row, c.rows (.block d) i = some row ∧ trueRow ρ row := by
  obtain ⟨i,Δ,cap,all⟩ := yes
  obtain ⟨Γ,eq,back⟩ := reverse_locate (named i) cap
  obtain ⟨row,cs,h⟩ := recover (Γ := Γ) (ρ := ρ) (l := c.matrix.l i)
    (r := c.matrix.r i) (fun j => by
      obtain ⟨x,y,le,re,test⟩ := all j
      exact ⟨x,y,back _ _ le,back _ _ re,test⟩)
  exact ⟨i,row,by simp [rows,eq,cs],h⟩

end InvarGenT.Progress.Screen
