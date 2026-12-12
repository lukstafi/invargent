import JCA.Thesis.Budget

/- Chapter 6, the indexed payload family. The type of a scheme permits
   any number of auxiliary variables and arbitrary constructor terms in
   its interface, subject to one finite conjunction of equations. -/
namespace JCA.Thesis.Payload
open Tuples

variable {S X I : Type} {rank : S → Nat}

def Atomic : Tree rank → Prop
  | .node k _ => rank k = 0

theorem fixed {p : Pattern rank X} {r : Tree rank} {θ : X → Tree rank}
    (atom : Atomic r) (hit : p.eval θ = r) (notHole : ∀ x, p ≠ .hole x)
    (φ : X → Tree rank) : p.eval φ = r := by
  cases p with
  | hole x => exact (notHole x rfl).elim
  | node k args =>
    subst r
    change rank k = 0 at atom
    rw [Pattern.eval,Pattern.eval]
    congr 1
    funext j
    exact (Nat.not_lt_zero j.val (atom ▸ j.isLt)).elim

theorem keep {p : Pattern rank X} {r : Tree rank} {θ φ : X → Tree rank}
    (atom : Atomic r) (hit : p.eval θ = r)
    (same : ∀ x, p = .hole x → φ x = θ x) : p.eval φ = r := by
  cases p with
  | hole x => exact (same x rfl).trans hit
  | node => exact fixed atom hit (fun _ h => by contradiction) φ

variable [DecidableEq I] (a : Tree rank)

/-- The last coordinate, indexed by none, is the payload type.
    Constructor i fixes every input index other than i to a. -/
def axis (i : I) (v : Tree rank) : Option I → Tree rank
  | none => v
  | some j => if j = i then v else a

def Safe (r : Option I → Tree rank) :=
  ∀ i, (∀ j, j ≠ i → r (some j) = a) → r none = r (some i)

def Sound (d : Scheme rank (Option I)) := ∀ r, d.Admit r → Safe a r

theorem safe_axis (i : I) (t : Tree rank) : Safe a (axis a i t) := by
  intro j hj
  by_cases same : j = i
  · simp [axis,same]
  · have h := hj i (Ne.symm same)
    simpa [axis,same] using h

/-- Two distinct marked calls force the wrong output at the common
    all-a input. Unification reduces a written scheme to one pattern. -/
theorem separated {a b : Tree rank} (aa : Atomic a) (ab : Atomic b) (diff : a ≠ b)
    {d : Scheme rank (Option I)} (sound : Sound a d) {i j : I}
    (ri : d.Admit (axis a i b)) (rj : d.Admit (axis a j b)) : i = j := by
  classical
  by_cases eq : i = j
  · exact eq
  obtain ⟨p,instances⟩ := Scheme.pattern ri
  obtain ⟨θ,first⟩ := (instances _).mp ri
  obtain ⟨φ,second⟩ := (instances _).mp rj
  have bi : (p (some i)).eval θ = b := by simpa [axis] using (first (some i)).symm
  have ai : (p (some i)).eval φ = a := by simpa [axis,eq] using (second (some i)).symm
  have hole : ∃ x, p (some i) = .hole x := by
    apply Classical.byContradiction
    intro miss
    exact diff ((fixed aa ai (fun x h => miss ⟨x,h⟩) θ).symm.trans bi)
  obtain ⟨x,hx⟩ := hole
  rw [hx,Pattern.eval] at ai bi
  let ψ := fun y => if y = x then a else θ y
  let r := fun z => (p z).eval ψ
  have ok : Safe a r := sound r ((instances r).mpr ⟨ψ,fun _ => rfl⟩)
  have all (k : I) : r (some k) = a := by
    by_cases same : k = i
    · subst k; simp [r,hx,Pattern.eval,ψ]
    have initial : (p (some k)).eval θ = a := by simpa [axis,same] using (first (some k)).symm
    apply keep aa initial
    intro y h
    have ne : y ≠ x := by
      intro e
      rw [h,e,Pattern.eval,bi] at initial
      exact diff initial.symm
    simp [ψ,ne]
  have out : r none = b := by
    apply keep (p := p none) ab (show (p none).eval θ = b from (first none).symm)
    intro y h
    have ne : y ≠ x := by
      intro e
      have eqn : (p none).eval φ = b := (second none).symm
      rw [h,e,Pattern.eval,ai] at eqn
      exact diff eqn
    simp [ψ,ne]
  exact (diff ((all i).symm.trans ((ok i (fun k _ => all k)).symm.trans out))).elim

def constructorScheme (i : I) : Scheme rank (Option I) where
  X := Unit
  equations := []
  tuple
    | none => .hole ()
    | some j => if j = i then .hole () else Pattern.lift a

theorem constructor_iff {r : Option I → Tree rank} (i : I) :
    (constructorScheme a i).Admit r ↔ ∃ t, r = axis a i t := by
  constructor
  · rintro ⟨θ,_,inst⟩
    refine ⟨θ (),?_⟩
    funext k
    rw [inst]
    cases k with
    | none => rfl
    | some j => by_cases h : j = i <;> simp [axis,constructorScheme,h,Pattern.eval]
  · rintro ⟨t,rfl⟩
    refine ⟨fun _ => t,by simp [constructorScheme,JCA.Holds],?_⟩
    rintro (_ | j)
    · rfl
    · by_cases h : j = i <;> simp [axis,constructorScheme,h,Pattern.eval]

theorem constructor_sound (i : I) : Sound a (constructorScheme a i) := by
  intro r h
  obtain ⟨t,rfl⟩ := (constructor_iff a i).mp h
  exact safe_axis a i t

/-- For the two-constructor payload this rules out a single sound common
    generalization, even allowing auxiliary type equations. -/
theorem no_principal {a b : Tree rank} (aa : Atomic a) (ab : Atomic b) (diff : a ≠ b)
    {i j : I} (ne : i ≠ j) (d : Scheme rank (Option I)) (sound : Sound a d)
    (left : ∀ r, (constructorScheme a i).Admit r → d.Admit r)
    (right : ∀ r, (constructorScheme a j).Admit r → d.Admit r) : False :=
  ne (separated aa ab diff sound (left _ ((constructor_iff a i).mpr ⟨b,rfl⟩))
    (right _ ((constructor_iff a j).mpr ⟨b,rfl⟩)))

end JCA.Thesis.Payload

namespace JCA.Thesis.Payload
open Tuples

variable {S : Type} {rank : S → Nat} {m : Nat}

private theorem distinct_entries {f : Fin m → Nat} (inj : ∀ i j, f i = f j → i = j) :
    (List.ofFn f).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨i,h⟩ := List.mem_ofFn.mp mem
      exact Fin.succ_ne_zero i (inj _ _ h)
    · exact ih (fun i j h => Fin.succ_inj.mp (inj i.succ j.succ h))

/-- Even if different schemes cover different parts of one constructor's
    axis, the marked applications alone force at least m output schemes. -/
theorem lower {a b : Tree rank} (aa : Atomic a) (ab : Atomic b) (diff : a ≠ b)
    (ds : List (Scheme rank (Option (Fin m)))) (sound : ∀ d ∈ ds, Sound a d)
    (covers : ∀ i, ∃ d ∈ ds, d.Admit (axis a i b)) : m ≤ ds.length := by
  have pick (i : Fin m) : ∃ n : Fin ds.length, (ds.get n).Admit (axis a i b) := by
    obtain ⟨d,mem,hit⟩ := covers i
    obtain ⟨n,rfl⟩ := List.get_of_mem mem
    exact ⟨n,hit⟩
  let f := fun i => (pick i).choose
  have inj (i j : Fin m) (eq : (f i).val = (f j).val) : i = j := by
    have hit : (ds.get (f i)).Admit (axis a i b) := (pick i).choose_spec
    rw [show f i = f j from Fin.ext eq] at hit
    exact separated aa ab diff (sound _ (ds.get_mem (f j))) hit (pick j).choose_spec
  have cap : (List.ofFn (fun i => (f i).val)).length ≤ (List.range ds.length).length := by
    apply length_bound (distinct_entries inj)
    intro z mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact List.mem_range.mpr (f i).isLt
  simpa using cap

/-- The m constructor schemes cover all values along every axis. -/
theorem upper (a : Tree rank) (m : Nat) :
    ∃ ds : List (Scheme rank (Option (Fin m))), ds.length = m ∧
      (∀ d ∈ ds, Sound a d) ∧ ∀ i v, ∃ d ∈ ds, d.Admit (axis a i v) := by
  refine ⟨List.ofFn (fun i => constructorScheme a i),by simp,?_,?_⟩
  · intro d mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact constructor_sound a i
  · exact fun i v => ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,(constructor_iff a i).mpr ⟨v,rfl⟩⟩

end JCA.Thesis.Payload
