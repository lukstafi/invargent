import JCA.Designated.Calls

namespace JCA.Designated.Tracks

variable {S B : Type} {rank : S → Nat}

def shades : List Shade := [false,true].flatMap fun p => (List.ofFn (id : Index → Index)).map
  (fun i => (p,i))

theorem all_shades (c) : c ∈ shades := by
  obtain ⟨b,i⟩ := c
  exact List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨i,
    List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩⟩

variable (root : Tree rank) (rules : List (Tree rank × Tree rank)) (letters : List S)
    (labels : List B)

def system (rules : List (Tree rank × Tree rank)) : Rules rank := fun x y => (x,y) ∈ rules

def tags : List (Stamp rank B) :=
  .shade :: (labels.map Stamp.endAt ++ labels.map Stamp.last ++
    rules.map (fun e => Stamp.change e.1 e.2) ++
    letters.map (fun g => Stamp.change root (Tree.node g fun _ => root)))

def keys : List (Key rank B) :=
  shades.flatMap fun c => shades.flatMap fun d =>
    (tags root rules letters labels).map (fun k => ⟨c,d,k⟩)

variable (all : ∀ s, s ∈ letters) (full : ∀ b, b ∈ labels)

include all full in
theorem bounded (k : Key rank B) (enabled : Enabled (table root (system rules)) k) :
    k ∈ keys root rules letters labels := by
  obtain ⟨c,d,k⟩ := k
  refine List.mem_flatMap.mpr ⟨c,all_shades _,List.mem_flatMap.mpr ⟨d,all_shades _,
    List.mem_map.mpr ⟨k,?_,rfl⟩⟩⟩
  cases k with
  | shade => exact .head _
  | endAt b => exact .tail _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,full b,rfl⟩))))
  | last b => exact .tail _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,full b,rfl⟩))))
  | change x y =>
    have h : table root (system rules) c.1 x y := enabled.2
    cases e : c.1 <;> rw [e,table] at h
    · obtain ⟨rfl,g,rfl⟩ := h
      exact .tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,all g,rfl⟩))
    · exact .tail _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(x,y),h,rfl⟩)))

def code {R : Bool → Rules rank} (s : Slot R B) := (s.1.val,s.2)

theorem injective {R : Bool → Rules rank} {s t : Slot R B} (e : code s = code t) : s = t :=
  Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2

include all full in
/-- Neither data values nor the reachability query occur in the finite
    list of possible probe indices. Each enabled edge gives two slots. -/
theorem finite (s : Slot (table root (system rules)) B) :
    code s ∈ (keys root rules letters labels).flatMap (fun k => [(k,false),(k,true)]) :=
  List.mem_flatMap.mpr ⟨s.1.val,bounded root rules letters labels all full _ s.1.property,
    by unfold code; cases s.2 <;> simp⟩

end JCA.Designated.Tracks
