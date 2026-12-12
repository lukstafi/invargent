import JCA.StackLog.Sound

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

variable (M : List (Edge Q A)) (z : Config Q A) [DecidableEq A]

def column (m : Op A) (w : List A) := extend M w (.leaf (.move m))

theorem parse_column (w : List A) {m : Op A} (h : m ≠ .empty) :
    parse M (column M m w) = .column m := by
  suffices ∀ t, parse M t = .column m → parse M (extend M w t) = .column m from this _ rfl
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih =>
    intro t k
    rw [extend]; apply ih
    simp [parse,k,start,join,h]

theorem emit_column {m : Op A} {a b : List A} (h : m.Step a b) :
    ∃ t, parse M t = .column m ∧ read M z false t = word M a ∧ read M z true t = word M b := by
  cases m with
  | empty =>
    obtain ⟨rfl,rfl⟩ := (show a = [] ∧ b = [] from h)
    exact ⟨.leaf (.move .empty),rfl,rfl,rfl⟩
  | stay =>
    change b = a at h
    subst b
    exact ⟨column M .stay a,parse_column M _ (by simp),
      read_extend M z false _ _,read_extend M z true _ _⟩
  | push c =>
    change b = c::a at h
    subst b
    exact ⟨column M (.push c) a,parse_column M _ (by simp),
      read_extend M z false _ _,read_extend M z true _ _⟩
  | pop c =>
    change a = c::b at h
    subst a
    exact ⟨column M (.pop c) b,parse_column M _ (by simp),
      read_extend M z false _ _,read_extend M z true _ _⟩

theorem emit_step {x y : Config Q A} (h : Step M x y) :
    ∃ t, parse M t = .step ∧ read M z false t = record M x ∧ read M z true t = record M y := by
  obtain ⟨e,mem,k⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨hx,hy,ha,hb⟩ := (step_iff ..).mp k
  obtain ⟨a,pa,la,ra⟩ := emit_column M z ha
  obtain ⟨b,pb,lb,rb⟩ := emit_column M z hb
  refine ⟨.fork (.fork (.leaf (.use i)) a) b,?_,?_,?_⟩
  · simp [parse,start,join,pa,pb]
  · simp [la,lb,image,record,hx]
  · simp [ra,rb,image,record,hy]

theorem emit {x : Config Q A} (run : Stacks.Run M x z) :
    ∃ t u, parse M t = .trace ∧ parse M u = .raw ∧ (∀ b, read M z b u = u) ∧
      read M z false t = .fork (record M x) u ∧ read M z true t = u := by
  induction run with
  | refl => exact ⟨.leaf .stop,.leaf .nil,rfl,rfl,fun _ => rfl,rfl,rfl⟩
  | @cons x y z h _ ih =>
    obtain ⟨t,u,p,q,f,a,b⟩ := ih
    obtain ⟨s,g,c,d⟩ := emit_step M z h
    refine ⟨.fork s t,.fork (record M y) u,?_,?_,?_,?_,?_⟩
    · rw [parse,g,p]; rfl
    · rw [parse,parse_record,q]; rfl
    · intro k; rw [read_fork,read_record,f]
    · rw [read_fork,c,a]
    · rw [read_fork,d,b]

theorem valid_iff (x : Config Q A) :
    (∃ t u, Valid M z x t u) ↔ Stacks.Run M x z := by
  constructor
  · rintro ⟨t,u,h⟩; exact recover M z h
  · intro run
    obtain ⟨t,u,p,q,f,a,b⟩ := emit M z run
    exact ⟨t,u,(accept_iff ..).mpr ⟨p,q⟩,by rw [a,f],by rw [b,f]⟩

end JCA.StackLog
