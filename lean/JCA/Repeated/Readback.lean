import JCA.Repeated.Records

namespace JCA.Repeated.Machine
open History History.T

variable {Q : Type} (M : Machine Q)

/-- Interpret a bottom-up state on any input tree. A list has the
    property that any successful shift gives a run from its first row. -/
def Meaning (t : T M.G) : M.Check → Prop
  | .tick => t = atom .tick
  | .count a => ∃ n, a.Allows n ∧ t = M.counter a n
  | .event i => t = atom (.event i)
  | .expect b =>
      ∃ i : Fin M.code.length, ∃ n, (M.code.get i).left.Allows n ∧ (M.code.get i).right = b ∧
        t = pair (atom (.event i)) (M.counter (M.code.get i).left n)
  | .move => ∃ i n m, (M.code.get i).Enabled n m ∧ t = M.entry i n m
  | .list => ∀ v, t.bind (M.image false) = pair (showConfig v) (t.bind (M.image true)) → M.Runs v
  | .bad => True

theorem atom_ok (x : M.G) : M.Meaning (atom x) (M.glyph x) := by
  cases x with
  | tick | event => rfl
  | tip => exact ⟨0,fun _ => rfl,rfl⟩
  | last =>
    intro v eq
    have same : M.stop = v := show_inj (T.pair.inj eq).1
    subst v
    exact .done

theorem append {x y : T M.G} (a : M.Meaning x .move) (b : M.Meaning y .list) :
    M.Meaning (pair x y) .list := by
  obtain ⟨i,n,m,ok,rfl⟩ := a
  intro v eq
  rw [bind_pair,bind_pair,entry_image,entry_image] at eq
  obtain ⟨start,tail⟩ := T.pair.inj eq
  rw [← show_inj start]
  exact .step (List.get_mem _ i) ok (b _ tail)

theorem combine_ok {x y : T M.G} {a b : M.Check}
    (l : M.Meaning x a) (r : M.Meaning y b) :
    M.Meaning (pair x y) (M.combine a b) := by
  unfold combine
  split
  · rename_i op
    split
    · trivial
    · rename_i ne
      obtain ⟨n,_,rfl⟩ := r
      exact ⟨n+1,fun e => (ne e).elim,congrArg (fun t => pair t _) l⟩
  · rename_i i op
    split
    · rename_i eq
      subst op
      obtain ⟨n,ok,rfl⟩ := r
      exact ⟨i,n,ok,rfl,congrArg (fun t => pair t _) l⟩
    · trivial
  · rename_i b op
    split
    · rename_i eq
      subst op
      obtain ⟨i,n,ok,rfl,rfl⟩ := l
      obtain ⟨m,yes,rfl⟩ := r
      exact ⟨i,n,m,⟨ok,yes⟩,rfl⟩
    · trivial
  · exact M.append l r
  · trivial

theorem sound (t : T M.G) : M.Meaning t (M.check t) := by
  induction t with
  | atom x => exact M.atom_ok x
  | pair _ _ ih jh => exact M.combine_ok ih jh

theorem decode {initial : Config Q} (h : M.diagram.Shift (showConfig initial)) :
    M.Runs initial := by
  obtain ⟨t,accept,eq⟩ := h
  have p := M.sound t
  rw [show M.check t = .list from accept] at p
  exact p _ eq

theorem shift_iff (initial : Config Q) :
    M.diagram.Shift (showConfig initial) ↔ M.Runs initial :=
  ⟨M.decode,M.encode⟩

end JCA.Repeated.Machine
