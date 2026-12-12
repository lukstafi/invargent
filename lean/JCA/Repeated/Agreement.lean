import JCA.Repeated.Colors

namespace JCA.Repeated.History.Diagram
open T Binary Label

variable {A B U : Type} (D : Diagram A B U)
  (a : Cover A) (u : Cover U)

def Agreement (start : T B) (x y z l r w : Point A B U) :=
  let R := D.table a u
  Goes R x (atom (state (some false) D.good)) ∧
  Goes R y (atom (state (some true) D.good)) ∧
  Goes R z (atom (state none D.good)) ∧
  Goes R x l ∧ Goes R z l ∧ Goes R y r ∧ Goes R z r ∧
  Goes R x w ∧ Goes R (pair (start.map out) y) w

theorem check (r : Role) (t : T A) :
    Goes (D.table a u) (t.map (mark r)) (atom (state r (t.fold D.leaf D.node))) := by
  induction t with
  | atom => exact .step ((D.rule_iff a u).mpr (.leaf _ _))
  | pair _ _ ih jh =>
    exact .chain (.both ih jh) (.step ((D.rule_iff a u).mpr (.branch _ _ _)))

theorem share (i : Bool) (t : T A) :
    Goes (D.table a u) (t.map (mark (some i))) (t.map (copy i)) ∧
    Goes (D.table a u) (t.map (mark none)) (t.map (copy i)) := by
  induction t with
  | atom =>
    exact ⟨.step ((D.rule_iff a u).mpr (.side _ _)),.step ((D.rule_iff a u).mpr (.center _ _))⟩
  | pair _ _ ih jh => exact ⟨.both ih.1 jh.1,.both ih.2 jh.2⟩

theorem project (i : Bool) (t : T A) :
    Goes (D.table a u) (t.map (mark (some i))) ((t.bind (D.image i)).map out) := by
  induction t with
  | atom => exact .step ((D.rule_iff a u).mpr (.project _ _))
  | pair _ _ ih jh => exact .both ih jh

theorem witness {start : T B} (h : D.Shift start) :
    ∃ x y z l r w, D.Agreement a u start x y z l r w := by
  obtain ⟨t,accepted,eq⟩ := h
  have ok (i) := D.check a u i t
  simp only [accepted] at ok
  have left := D.share a u false t
  have right := D.share a u true t
  refine ⟨_,_,_,_,_,_,ok _,ok _,ok _,left.1,left.2,right.1,right.2,D.project a u false t,?_⟩
  rw [eq,map_pair]
  exact .both (.same _) (D.project a u true t)

theorem test_map (r : Role) (t : T A) :
    (t.map (mark r)).fold D.test D.node = t.fold D.leaf D.node := by
  induction t with
  | atom => rfl
  | pair _ _ ih jh => rw [map_pair,T.fold,T.fold,ih,jh]

/-- The two like-colored images must come from a single history.
    Agreement of the unlike-colored images then enforces the shift. -/
theorem recover (default : A) {start : T B} {x y z l r w : Point A B U}
    (h : D.Agreement a u start x y z l r w) : D.Shift start := by
  obtain ⟨hx,hy,hz,xl,zl,yr,zr,xw,yw⟩ := h
  obtain ⟨cx,ok⟩ := D.checked _ hx
  have cy := (D.checked _ hy).1
  have cz := (D.checked _ hz).1
  have cl := copy_meet false (D.descendants _ xl (current cx)) (D.descendants _ zl (current cz))
  have cr := copy_meet true (D.descendants _ yr (current cy)) (D.descendants _ zr (current cz))
  have init : (start.map out).All (colors (A := A) (U := U) (some true)) :=
    T.all_map _ _ (fun _ => by simp [colors])
  have cw := output_meet (D.descendants _ xw (current cx))
    (D.descendants _ yw ⟨init,current cy⟩)
  obtain ⟨cleanX,xl'⟩ := D.copied default xl cl
  obtain ⟨cleanY,yr'⟩ := D.copied default yr cr
  have same : y.map (erase default) = x.map (erase default) := by
    rw [xl',yr',← (D.copied default zl cl).2,← (D.copied default zr cr).2]
  let t := x.map (erase default)
  have xt : x = t.map (mark (some false)) := pure default cx cleanX
  have yt : y = t.map (mark (some true)) := (pure default cy cleanY).trans (congrArg _ same)
  refine ⟨t,?_,?_⟩
  · rw [xt,test_map] at ok; exact ok
  · have eq := (D.displayed start xw cw).trans (D.displayed start yw cw).symm
    rw [xt,yt,bind_pair,display_out,bind_map _ _ t,bind_map _ _ t] at eq
    exact eq

end JCA.Repeated.History.Diagram
