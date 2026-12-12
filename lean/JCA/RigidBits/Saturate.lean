import JCA.RigidBits.Support

namespace JCA.RigidBits.Congruence
open Chains RationalSearch.Merge
variable {C : Type} [DecidableEq C] (H : List (Hyp C)) (extra : List (Data C))

def direct : List (Edge (support H extra).length) :=
  H.attach.map fun p =>
    let m := given H extra p.val p.property
    (code H extra p.val.1 m.1,code H extra p.val.2 m.2)

/-- Identify parents of identified children, without identifying
    the children of equivalent parents. -/
def demands (T : Classes H extra) : List (Edge (support H extra).length) :=
  let xs := (support H extra).attach
  direct H extra ++ xs.flatMap fun p => xs.flatMap fun q =>
    if form H extra T p.val = form H extra T q.val then
      [(code H extra p.val p.property,code H extra q.val q.property)]
    else []

def classes := solve (demands H extra)

theorem sound : Respects (label H extra) (classes H extra) := by
  apply preserve _ _ _ (fun _ => rfl)
  intro T ok p m
  rcases List.mem_append.mp m with hyp | more
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hyp
    simp only [label_code]
    exact (same H).mpr (.hyp _ e.property)
  obtain ⟨a,_,rest⟩ := List.mem_flatMap.mp more
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp rest
  split at h
  · obtain rfl := List.mem_singleton.mp h
    simp only [label_code]
    exact (same H).mpr (sound_form H extra ok a.property b.property (by assumption))
  · contradiction

def idOf (p : Data C) (m : p ∈ support H extra) :=
  classes H extra (code H extra p m)

theorem sound_id {p q : Data C} {m : p ∈ support H extra} {h : q ∈ support H extra}
    (eq : idOf H extra p m = idOf H extra q h) : Equates H p q := by
  have sameLabel := congrArg (label H extra) eq
  rw [idOf,idOf,sound H extra,sound H extra,label_code,label_code] at sameLabel
  exact (same H).mp sameLabel

theorem implied {p q : Data C} {m : p ∈ support H extra} {h : q ∈ support H extra}
    (eq : form H extra (classes H extra) p = form H extra (classes H extra) q) :
    idOf H extra p m = idOf H extra q h := by
  apply solved (demands H extra) (code H extra p m,code H extra q h)
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨⟨p,m⟩,List.mem_attach _ _,List.mem_flatMap.mpr
    ⟨⟨q,h⟩,List.mem_attach _ _,?_⟩⟩
  change form H extra (solve (demands H extra)) p = form H extra (solve (demands H extra)) q at eq
  simp only [if_pos eq,List.mem_singleton]

theorem merged {p : Hyp C} (m : p ∈ H) :
    idOf H extra p.1 (given H extra p m).1 = idOf H extra p.2 (given H extra p m).2 := by
  apply solved (demands H extra) (code H extra p.1 (given H extra p m).1,
    code H extra p.2 (given H extra p m).2)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨p,m⟩,List.mem_attach _ _,rfl⟩)

end JCA.RigidBits.Congruence
