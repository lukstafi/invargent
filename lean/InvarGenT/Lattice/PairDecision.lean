import InvarGenT.Lattice.Propositional
import InvarGenT.Lattice.Binary

namespace InvarGenT.Lattice.Pair
variable {p : Order}

def indices (p : Order) : List (Fin p.k) := List.ofFn id
def slots (p : Order) : List (Slot p) := none :: (indices p).map some

def rows (p : Order) : List (Row p) :=
  (indices p).flatMap fun i =>
    (slots p).flatMap fun j => (slots p).map fun k => (i,j,k)

theorem length_flat {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]

theorem size (p : Order) : (rows p).length = p.k * ((p.k+1)*(p.k+1)) := by
  rw [rows,length_flat _ _ ((p.k+1)*(p.k+1))]
  · simp [indices]
  · intro i
    rw [length_flat _ _ (p.k+1)] <;> simp [slots,indices]

theorem member (r : Row p) : r ∈ rows p := by
  have mem (i : Fin p.k) : i ∈ indices p := List.mem_ofFn.mpr ⟨i,rfl⟩
  have slot (s : Slot p) : s ∈ slots p := by
    cases s <;> simp [slots,mem]
  obtain ⟨i,j,k⟩ := r
  exact List.mem_flatMap.mpr ⟨i,mem _,List.mem_flatMap.mpr ⟨j,slot _,
    List.mem_map.mpr ⟨k,slot _,rfl⟩⟩⟩

def test (es : List (Edge p)) :=
  (rows p).all fun r => !excluded r || refute es (edge r)

theorem test_iff (es : List (Edge p)) : test es ↔ Tests es := by
  simp only [test,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',refute_iff,Tests]
  constructor
  · intro all r bad
    exact (all r (member r)).resolve_left (by simp [bad])
  · intro h r _
    cases eq : excluded r with
    | true => exact .inr (h r eq)
    | false => exact .inl rfl

def satisfiable (es : List (Edge p)) := feasible es && test es
def entails (es : List (Edge p)) (e : Edge p) := !(test es && refute es e)

theorem satisfiable_iff (es : List (Edge p)) : satisfiable es ↔ Sat es := by
  rw [satisfiable,Bool.and_eq_true,feasible_iff,test_iff,sat_iff,and_comm]

theorem entails_iff (es : List (Edge p)) (e : Edge p) : entails es e ↔ Valid es e := by
  rw [entails,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,test_iff,refute_iff,
    ← invalid_iff,Classical.not_not]

namespace Control
open Binary

def three : Edge Binary.p := ⟨.gen ⟨0,by decide⟩,.join (.gen ⟨1,by decide⟩) (.join (.gen ⟨2,by decide⟩) (.gen ⟨3,by decide⟩))⟩

theorem yes : satisfiable [three] :=
  (satisfiable_iff _).mpr ⟨exampleModel,binary,exampleModel.g,by
    intro t h; cases List.mem_singleton.mp h; exact Binary.covered⟩

theorem no : Lattice.sat [three] = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,n,_,ok⟩ := (Lattice.sat_iff _).mp h
  exact no_finite n (ok three (.head _))

end Control
end InvarGenT.Lattice.Pair
