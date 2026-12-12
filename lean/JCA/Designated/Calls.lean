import JCA.Designated.Ledger

namespace JCA.Designated.Tracks
open Raw

variable {S B X : Type} {rank : S → Nat}

/-- Expressions in the public port names. A quote stands for a fixed
    ground term, independent of the call. -/
inductive Body (rank : S → Nat) (B X : Type) where
  | quote (u : Raw rank B)
  | port (x : X)
  | ctor (g : S) (tag : Body rank B X) (args : Fin (rank g) → Body rank B X)
  | cell (b : B) (tag head tail : Body rank B X)

def readAt (v : X → Raw rank B) : Body rank B X → Raw rank B
  | .quote u => u
  | .port x => v x
  | .ctor g tag args => ctor g (readAt v tag) (fun i => readAt v (args i))
  | .cell b u x t => cell b (readAt v u) (readAt v x) (readAt v t)

variable {R : Bool → Rules rank} {goal : B → Shade → Raw rank B} {s t : Raw rank B}

theorem call_iff : Call R goal s t ↔
    ∃ p : Body rank B (Slot R B), readAt (left goal) p = s ∧ readAt right p = t := by
  constructor
  · intro h
    induction h with
    | literal => exact ⟨.quote _,rfl,rfl⟩
    | select f =>
      obtain ⟨i,a,b⟩ := port_index f
      exact ⟨.port i,a,b⟩
    | @byCtor g a b xs ys _ _ tag args =>
      refine ⟨.ctor g tag.choose (fun i => (args i).choose),?_,?_⟩
      · rw [readAt,tag.choose_spec.1]
        exact congrArg _ (funext fun i => (args i).choose_spec.1)
      · rw [readAt,tag.choose_spec.2]
        exact congrArg _ (funext fun i => (args i).choose_spec.2)
    | @byCell b _ _ _ _ _ _ _ _ _ u x z =>
      refine ⟨.cell b u.choose x.choose z.choose,?_,?_⟩
      · rw [readAt,u.choose_spec.1,x.choose_spec.1,z.choose_spec.1]
      · rw [readAt,u.choose_spec.2,x.choose_spec.2,z.choose_spec.2]
  · rintro ⟨p,rfl,rfl⟩
    induction p with
    | quote => exact .literal _
    | port i => exact .select (probe goal i)
    | ctor _ _ _ tag args => exact .byCtor tag args
    | cell _ _ _ _ u x z => exact .byCell u x z

def Compares (R : Bool → Rules rank) (goal : B → Shade → Raw rank B) (s t : Raw rank B) :=
  ∃ p q : Body rank B (Slot R B),
    readAt (left goal) p = s ∧ readAt (left goal) q = t ∧ readAt right p = readAt right q

theorem compares_iff : Compares R goal s t ↔ Near R goal s t := by
  rw [← joined_iff]
  constructor
  · rintro ⟨p,q,h,g,eq⟩
    exact ⟨_,call_iff.mpr ⟨p,h,rfl⟩,call_iff.mpr ⟨q,g,eq.symm⟩⟩
  · rintro ⟨u,a,b⟩
    obtain ⟨p,h,e⟩ := call_iff.mp a
    obtain ⟨q,g,f⟩ := call_iff.mp b
    exact ⟨p,q,h,g,e.trans f.symm⟩

variable (root : Tree rank) (W : Rules rank) (u v : Pattern rank X)

/-- A single ordinary data assignment fixes all left endpoints. The
    right endpoints are constants independent of that assignment. Each
    request compares two bodies at the same pair of calls. -/
def Requests :=
  ∃ (D : Data rank X) (z : Option X → Row rank (Option X)),
    let compare := Compares (table root W) (endpoint D v)
    (∀ b i, compare (z b i) (z b (inc i))) ∧
    (∀ x i j, let c := prev false i j
              compare (cons (some x) c root (z (some x) c.2)) (z (some x) i)) ∧
    (∀ x i j, compare (D x (fromTrack .copy i j)) (D x (true,i))) ∧
    (∀ i j, let c := prev true i j
            compare (cell none (ink c) (display D c u) (z none c.2)) (z none i))

/-- Directed reachability reduces to a simultaneous system of
    symmetric comparisons, with *no* scope restriction on either body. -/
theorem requests_iff :
    Requests root W u v ↔ ∃ d, Reach W (u.eval d) (v.eval d) := by
  rw [← directed_iff root]
  simp only [Requests,Test,Horizontal,Vertical,compares_iff]

end JCA.Designated.Tracks
