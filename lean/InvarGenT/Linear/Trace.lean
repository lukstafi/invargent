import InvarGenT.Linear.Combination

namespace InvarGenT.Linear.Trace

structure Tagged where
  row : Row
  proof : Combination

def Checked (rs : Rows) (ts : List Tagged) :=
  ∀ t ∈ ts, t.proof.replay rs = some t.row

def start (rs : Rows) : List Tagged :=
  rs.zipIdx.map fun (x,i) => ⟨x,.source i⟩

theorem start_checked (rs : Rows) : Checked rs (start rs) := by
  intro t ht
  obtain ⟨⟨x,i⟩,m,rfl⟩ := List.mem_map.mp ht
  obtain ⟨_,hi,e⟩ := List.mem_zipIdx m
  change rs[i]? = some x
  exact List.getElem?_eq_some_iff.mpr ⟨by omega,e.symm⟩

def pair (x : Name) (p q : Tagged) : Tagged :=
  ⟨resolve x p.row q.row,
    .mix (-q.row.coeff x).toNat (p.row.coeff x).toNat p.proof q.proof⟩

def step (x : Name) (ts : List Tagged) :=
  let free := ts.filter (fun r => r.row.coeff x == 0)
  let pos := ts.filter (fun r => 0 < r.row.coeff x)
  let neg := ts.filter (fun r => r.row.coeff x < 0)
  free ++ pos.flatMap (fun p => neg.map (fun q => pair x p q))

theorem step_checked {rs : Rows} {ts : List Tagged} (h : Checked rs ts) (x : Name) :
    Checked rs (step x ts) := by
  intro t ht
  rcases List.mem_append.mp ht with m | m
  · exact h _ (List.mem_filter.mp m).1
  · obtain ⟨p,pm,m⟩ := List.mem_flatMap.mp m
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp m
    obtain ⟨pm,pos⟩ := List.mem_filter.mp pm
    obtain ⟨qm,neg⟩ := List.mem_filter.mp qm
    have a := of_decide_eq_true pos
    have b := of_decide_eq_true neg
    simp [pair,Combination.replay,h p pm,h q qm,
      Int.toNat_of_nonneg (show 0 ≤ -q.row.coeff x by omega),
      Int.toNat_of_nonneg (show 0 ≤ p.row.coeff x by omega),resolve]

/-- Replay the same projection choices as `refute`, carrying a proof
    expression on each surviving row. -/
def search (maxRows : Nat) : Nat → List Tagged → Option Tagged
  | 0, ts => ts.find? (fun t => t.row.absurd)
  | n+1, ts =>
    match ts.find? (fun t => t.row.absurd) with
    | some t => some t
    | none =>
      let live := ts.filter (fun t => !t.row.terms.isEmpty)
      if live.length > maxRows then none
      else match live with
        | ⟨⟨_,(x,_)::_⟩,_⟩ :: _ => search maxRows n (step x live)
        | _ => none

theorem search_checked {rs : Rows} {ts : List Tagged} {m n : Nat} {t : Tagged}
    (h : Checked rs ts) (result : search m n ts = some t) : t.proof.check rs := by
  have found (xs : List Tagged) (check : Checked rs xs)
      (hit : xs.find? (fun a => a.row.absurd) = some t) : t.proof.check rs := by
    rw [Combination.check,check _ (List.mem_of_find?_eq_some hit)]
    have ok := List.find?_some hit
    exact ok
  induction n generalizing ts with
  | zero => exact found _ h result
  | succ n ih =>
    rw [search] at result
    split at result
    · rename_i y e
      cases result; exact found _ h e
    · dsimp only at result
      split at result
      · contradiction
      split at result
      · apply ih _ result
        apply step_checked
        exact fun _ m => h _ (List.mem_filter.mp m).1
      · contradiction

def extract (rs : Rows) (maxRows : Nat := 64) (fuel : Nat := 32) :=
  (search maxRows fuel (start rs)).map Tagged.proof

theorem extract_check {rs : Rows} {m n : Nat} {c : Combination}
    (h : extract rs m n = some c) : c.check rs := by
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some.mp h
  exact search_checked (start_checked rs) hit

end InvarGenT.Linear.Trace
