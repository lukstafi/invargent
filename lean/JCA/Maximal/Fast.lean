import JCA.Maximal.Names

namespace JCA.Maximal.Search
open Pattern

variable {S X Y : Type} {rank : S → Nat} {n : Nat}
  [DecidableEq S] [DecidableEq Y]

def scan : Pattern rank Y → Choices (Pattern rank Y) (Pattern rank Nat)
  | .hole y, xs => cut (hole y) xs
  | .node g args, xs =>
    cut (node g args) xs ++
      (product (rank g) (fun i => scan (args i)) xs).map fun (ps,ys) => (node g ps,ys)

theorem cuts_first (p : Pattern rank Y) (xs) : cut p xs ⊆ scan p xs := by
  cases p with
  | hole => exact fun _ h => h
  | node => exact fun _ h => List.mem_append_left _ h

theorem scan_sound (p : Pattern rank Y) (xs q ys) (m : (q,ys) ∈ scan p xs) :
    xs <+: ys ∧ Read p q ys := by
  induction p generalizing xs q ys with
  | hole => exact cut_sound m
  | node g args ih =>
    rw [scan] at m
    rcases List.mem_append.mp m with h | h
    · exact cut_sound h
    obtain ⟨⟨ps,zs⟩,mem,eq⟩ := List.mem_map.mp h
    cases eq
    obtain ⟨ext,read⟩ := product_sound (fun i => scan (args i)) (fun i => Read (args i))
      ih (fun _ _ _ _ => read_more) mem
    refine ⟨ext,?_⟩
    intro σ binds
    rw [sub]
    exact congrArg (node g) (funext fun i => read i σ binds)

theorem scan_complete [DecidableEq X] (σ : X → Pattern rank Y)
    (p : Pattern rank X) (xs : List X) :
    ∃ ys, xs <+: ys ∧ Seen ys p ∧
      (rename ys p,ys.map σ) ∈ scan (p.sub σ) (xs.map σ) := by
  induction p generalizing xs with
  | hole x =>
    obtain ⟨ys,e,s,m⟩ := cut_complete σ x xs
    exact ⟨ys,e,s,cuts_first _ _ m⟩
  | node g args ih =>
    obtain ⟨ys,e,s,m⟩ := product_complete σ (fun i => scan ((args i).sub σ)) args ih xs
    refine ⟨ys,e,?_,?_⟩
    · rintro x ⟨i,h⟩; exact s i x h
    · rw [sub,scan]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)

def candidates (Q : Tuple rank n Y) : List (Candidate rank n) :=
  (product n (fun i => scan (Q i)) []).map Prod.fst

theorem sound (A : Alphabet rank) {P : Candidate rank n} {Q : Tuple rank n Y}
    (mem : P ∈ candidates Q) : Above (inst P) (inst Q) := by
  obtain ⟨⟨p,xs⟩,m,rfl⟩ := List.mem_map.mp mem
  have read := (product_sound (fun i => scan (Q i)) (fun i => Read (Q i))
    (fun i => scan_sound _) (fun _ _ _ _ => read_more) m).2
  refine (match_iff A ..).mpr ⟨fun i => xs[i]?.getD (lift A.base),?_⟩
  intro i
  exact read i _ (fun _ _ h => by rw [h]; rfl)

omit [DecidableEq S] [DecidableEq Y] in
theorem renamed [DecidableEq X] (P : Tuple rank n X) (xs : List X)
    (seen : ∀ i, Seen xs (P i)) (base : Tree rank) :
    inst (fun i => rename xs (P i)) = inst P := by
  funext g
  apply propext
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨fun x => ρ (xs.idxOf x),fun i => by simpa only [rename,eval_sub,eval] using h i⟩
  · rintro ⟨θ,h⟩
    refine ⟨fun j => (xs[j]?.map θ).getD base,?_⟩
    intro i
    simp only [h,rename,eval_sub]
    apply congr_eval
    intro x occ
    rw [eval,idx (seen i x occ)]
    rfl

theorem complete (A : Alphabet rank) (P : Tuple rank n X) (Q : Tuple rank n Y)
    (h : Above (inst P) (inst Q)) : ∃ T ∈ candidates Q, inst T = inst P := by
  classical
  obtain ⟨σ,e⟩ := (match_iff A P Q).mp h
  obtain ⟨ys,_,s,m⟩ := product_complete σ (fun i => scan ((P i).sub σ)) P
    (fun i => scan_complete σ _) []
  simp only [e,List.map_nil] at m
  exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,renamed P ys s A.base⟩

end JCA.Maximal.Search
