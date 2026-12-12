import InvarGenT.Shared.Intersection

namespace InvarGenT.Runtime.Shared.Service

inductive Addr where
  | service
  | packet
  | number (z : Int)

variable (s : Service) (z : Int)

def external : External := fun x a b =>
  x = 0 ∧ ∃ k, s.pre k ∧ a = .int 0 ∧ b = packet k

def call : Calls Addr := fun x a b => x = 0 ∧ a = .number 0 ∧ b = .packet

def store : Store Addr := fun _ => .service
def weak : Invariant := fun _ => True

def heap : Heap Addr
  | .service => .primitive 0
  | .packet => .block s.ctor (fun _ => Addr.number z)
  | .number x => .integer x

theorem models : Models (Has weak s.external (s.heap z)) store s.globals := by
  intro x t h
  unfold globals at h
  split at h
  · obtain ⟨k,pre,rfl⟩ := h
    exact .close (.primitive ⟨rfl,k,pre,rfl,rfl⟩)
  · contradiction

theorem contract (valid : ∀ k, s.pre k → s.post k z) :
    Contract weak s.external (s.heap z) call := by
  rintro x u v a b ⟨_,k,pre,rfl,rfl⟩ _ ⟨_,_,rfl⟩
  exact .close (.block (k := s.ctor) (fields := fun _ => Addr.number z)
    k z (valid k pre) (fun _ => .close (.integer _)))

theorem returned : Eval (s.heap z) call store request .packet :=
  .call (arg := .number 0) (.var 0) (.lit rfl) rfl ⟨rfl,rfl,rfl⟩

theorem opened :
    Reaches (s.heap z) call store s.client (store.extend [(1,Addr.number z)]) test :=
  .next .here (.opening (s.returned z)
    (.block (k := s.ctor) (fields := fun _ => Addr.number z)
      (vs := fun _ => [(1,Addr.number z)]) rfl (fun _ => .bind ..)))

theorem fails (bad : z ≠ 0) :
    ∃ δ e, Reaches (s.heap z) call store s.client δ e ∧
      Failure s.external weak (s.heap z) call δ e := by
  by_cases positive : 0 < z
  · exact ⟨_,_,s.opened z,.assertion (v := .number 0) (m := z) (n := 0)
      (.var 1) (.lit rfl) rfl rfl (by omega)⟩
  · exact ⟨_,_,.next (s.opened z) (.direct .leBody),
      .assertion (u := .number 0) (m := 0) (n := z) (.lit rfl) (.var 1) rfl rfl (by omega)⟩

theorem uncallable (empty : ¬∃ k, s.pre k) :
    Failure s.external weak (s.heap z) call store request := by
  refine .primitive (arg := .number 0) (.var 0) (.lit rfl) rfl ?_
  rintro ⟨_,_,⟨_,k,pre,_⟩,_⟩
  exact empty ⟨k,pre⟩

end InvarGenT.Runtime.Shared.Service
