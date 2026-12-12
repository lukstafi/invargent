import JCA.Counter.Write
import JCA.Counter.Sound

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S))

theorem scan_num (n : Nat) :
    scan M (num M n) = .raw ∨ scan M (num M n) = .tick := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    left
    rw [num,scan]
    rcases ih with h | h <;> rw [h] <;> rfl

theorem append_raw {l : Log M} (h : scan M l = .raw) (n : Nat) :
    scan M (.fork l (num M n)) = .raw := by
  rw [scan,h]
  rcases scan_num M n with h | h <;> rw [h] <;> rfl

theorem scan_record (x : Config S) : scan M (record M x) = .raw :=
  append_raw M (append_raw M (append_raw M (l := .leaf (.state x.state)) rfl _) _) _

theorem emit {x z : Config S} (run : Run M x z) :
    ∃ t u, scan M t = .trace ∧ scan M u = .raw ∧ Plain M u ∧
      read M z false t = .fork (record M x) u ∧ read M z true t = u := by
  induction run with
  | refl =>
    exact ⟨.leaf .done,.leaf .nil,rfl,rfl,fun _ _ => rfl,rfl,rfl⟩
  | @cons x y z h _ ih =>
    obtain ⟨t,u,p,q,f,a,b⟩ := ih
    obtain ⟨s,g,c,d⟩ := emit_step M z h
    refine ⟨.fork s t,.fork (record M y) u,?_,?_,?_,?_,?_⟩
    · rw [scan,g,p]; rfl
    · rw [scan,scan_record,q]; rfl
    · intro w k; rw [read,plain_record M y w k,f w k]
    · rw [read,c,a]
    · rw [read,d,b]

def Valid (x z : Config S) (t u : Log M) :=
  scan M (.fork t u) = .accept ∧
  read M z false t = .fork (record M x) (read M z false u) ∧
  read M z true t = read M z true u

theorem valid_iff (x z : Config S) :
    (∃ t u, Valid M x z t u) ↔ Run M x z := by
  constructor
  · rintro ⟨t,u,h,a,b⟩
    exact recover M z x t u h a b
  · intro run
    obtain ⟨t,u,p,q,f,a,b⟩ := emit M run
    exact ⟨t,u,by rw [scan,p,q]; rfl,by rw [a,f z false],by rw [b,f z true]⟩

end JCA.Counter
