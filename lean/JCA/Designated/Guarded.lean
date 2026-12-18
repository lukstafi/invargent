import JCA.Designated.Extract
import JCA.Designated.Layout

namespace JCA.Designated.Forbidden
open Pattern Certificate Branching

variable {S I : Type} {r : S → Nat} {d p : Nat} (P : Padding r)
    (F : Questions r d p I) (rigid : Bool) (K priv : Mask (size d p)) (mode : Rule)

def Instance (pub : Comparison (size d p)) :=
  HasLead (U d p rigid) K (comparison d p rigid) (T d p) mode
    (fun _ : Unit => premise P F) (fun _ => conclusion P F) pub priv

theorem converse (h : Instance P F rigid K priv mode (read d p)) : Observed F := by
  obtain ⟨_,_,lead,rows⟩ := no_private.mp h
  exact extract P F (W := U d p rigid)
    (fun i => by cases rigid <;> simp [U,pos] <;> omega)
    (by cases rigid <;> simp [U,pos] <;> omega) lead (rows ()).1 (rows ()).2

variable (subset : ∀ i, K i → T d p i)
include subset in
theorem escape {E : System r (size d p)} (solved : Solved (embed E)) :
    Escape (U d p rigid) K (comparison d p rigid) mode (embed E) := by
  apply both_suffice
  · intro _ _
    exact .inl fun ⟨i,h,o⟩ u hu _ => ⟨i,h,o,order_ok rigid u i hu (subset i h)⟩
  · exact ⟨solved,fun _ _ i h _ u hu _ => order_ok rigid u i hu (subset i h)⟩

def tuple {A : Type} (g k : A) (l : Fin p → A) (b : A) (x : Fin d → A) (e : A)
    (i : Name d p) : A :=
  match coord i with
  | .g => g
  | .k => k
  | .port j => l j
  | .tag => b
  | .data j => x j
  | .out => e

def play (g : Tree r) (e : (Name d p → Tree r) → Tree r)
    (t : Name d p → Tree r) (i : Name d p) :=
  if U d p rigid i then t i else if i = pos (.out : Coord d p) then e t else g

theorem play_legal (g : Tree r) (e : (Name d p → Tree r) → Tree r)
    (dep : ∀ t v, t (pos .tag) = v (pos .tag) → xs t = xs v → e t = e v) :
    (originalGame (U d p rigid)).Legal (play rigid g e) := by
  refine ⟨fun i hi _ => if_pos hi,?_⟩
  intro i hi t v same
  change ¬ U d p rigid i at hi
  simp only [play,if_neg hi]
  split
  · subst i
    apply dep
    · exact same _ (show U d p rigid (pos .tag) by cases rigid <;> simp [U,pos] <;> omega)
        (show pos _ < pos _ by simp [pos,Fin.lt_def] <;> omega)
    · funext j
      exact same (pos (.data j)) (show U d p rigid _ by cases rigid <;> simp [U,pos] <;> omega)
        (show pos _ < pos _ by simp [pos,Fin.lt_def] <;> omega)
  · rfl

theorem play_eq (g : Tree r) (e : (Name d p → Tree r) → Tree r) (t) :
    play rigid g e t (pos .g) = g ∧ play rigid g e t (pos .out) = e t ∧
    play rigid g e t (pos .tag) = t (pos .tag) ∧ xs (play rigid g e t) = xs t := by
  have all (i) (h : U d p rigid i) : play rigid g e t i = t i := if_pos h
  refine ⟨?_,?_,all _ ?_,funext fun i => all _ ?_⟩
  · have h : ¬ U d p rigid (pos .g) := by cases rigid <;> simp [U,pos]
    simp [play,h]
  · have h : ¬ U d p rigid (pos .out) := by simp [U,pos]
    simp [play,h]
  · cases rigid <;> simp [U,pos] <;> omega
  · cases rigid <;> simp [U,pos] <;> omega

variable (x : Fin d → Tree r) (b q : I → Pattern r (Fin p))

def answer : System r (size d p) :=
  [⟨hole (pos .g),bundle P ((names d).map (fun i => lift (x i))) ((names p).map port)
     (F.rows.map fun j => lift ((F.left j).eval x)) (F.rows.map fun j => lift ((F.right j).eval x))⟩,
   ⟨hole (pos .out),wrap P (hole (pos .tag)) (F.rows.map fun j => (b j).sub port)⟩,
   ⟨hole (pos .k),wrap P (hole (pos .tag)) (F.rows.map fun j => (q j).sub port)⟩]

theorem ans (t : Name d p → Tree r) :
    Holds (answer P F x b q) t ↔
      t (pos .g) = J P F x (ns t) ∧
      t (pos .out) = pack P (t (pos .tag)) (F.rows.map (atRow b (ns t))) ∧
      t (pos .k) = pack P (t (pos .tag)) (F.rows.map (atRow q (ns t))) := by
  simp [Holds,answer,J,port,eval,eval_sub,Function.comp_def]
  rfl

include P in
theorem solved_of {E : System r (size d p)} {cs : List (Coord d p)}
    (nd : cs.Nodup)
    (heads : (embed E).map head? = cs.map fun c => some (Sum.inl (pos c)))
    (indep : ∀ e ∈ E, ∀ c ∈ cs, ∀ t v, (∀ z, z ≠ pos c → t z = v z) →
      e.rhs.eval t = e.rhs.eval v) : Solved (embed E) := by
  rw [Solved,heads]
  refine ⟨Clauses.nodup_map nd (by simp),?_⟩
  intro e mem
  have m := List.mem_map_of_mem (f := head?) mem
  rw [heads] at m
  obtain ⟨c,_,eq⟩ := List.mem_map.mp m
  refine ⟨by rw [← eq]; rfl,?_⟩
  intro y occ hit
  obtain ⟨i,mi,eqi⟩ := List.mem_map.mp hit
  cases Option.some.inj eqi
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
  exact support P.alphabet ((embed_occ e.rhs _).mp ((mem_vars ..).mp occ)) (indep e me i mi)

theorem solved : Solved (embed (answer P F x b q)) := by
  apply solved_of P (cs := [.g,.out,.k]) (by simp) rfl
  intro e m c mc t v same
  have ports : ns t = ns v := by
    funext j; apply same; simp at mc; rcases mc with rfl|rfl|rfl <;> simp
  have tag : t (pos .tag) = v (pos .tag) := by
    apply same; simp at mc; rcases mc with rfl|rfl|rfl <;> simp
  simp only [answer,List.mem_cons,List.not_mem_nil,or_false] at m
  unfold ns at ports
  rcases m with rfl|rfl|rfl <;>
    simp only [eval_bundle,eval_wrap,List.map_map,Function.comp_def,eval_lift,eval_sub,port,eval,ports,tag]


def witnesses (l : Fin p → Pattern r (Name d p)) (k : Pattern r (Name d p)) :=
  tuple (hole (pos .g)) k l (hole (pos .tag)) data (hole (pos .out))

theorem permitted {pub : Comparison (size d p)} {l : Fin p → Pattern r (Name d p)} {k}
    (portOK : ∀ i j, occurs j (l i) → pub (pos (.port i)) j)
    (keyOK : ∀ j, occurs j k → pub (pos .k) j) : Allowed (T d p) pub (witnesses l k) := by
  constructor
  · intro i
    apply by_coord i
    intro c h
    cases c <;> simp [witnesses,tuple,data] <;> simp [T,pos] at h <;> omega
  · intro i
    apply by_coord i
    intro c h
    cases c <;> simp [witnesses,tuple] <;> first | exact keyOK | apply portOK | (simp [T,pos] at h <;> omega)

theorem instance_of {A : System r (size d p)} {pub}
    (esc : Escape (U d p rigid) K (comparison d p rigid) mode (embed A))
    (lead : Leading (U d p rigid) (T d p) (reads pub priv) (embed A))
    (active : ∃ t, Holds A t ∧ Holds (premise P F) t)
    (rel : ∀ t, Holds A t → Holds (premise P F) t → Holds (conclusion P F) t) :
    Instance P F rigid K priv mode pub :=
  ⟨Empty,_,single_iff.mpr ⟨esc,lead,active,rel⟩⟩

include subset in
theorem guarded_iff : Instance P F rigid K priv mode (read d p) ↔ Observed F := by
  classical
  refine ⟨converse P F rigid K priv mode,?_⟩
  rintro ⟨x,w,h⟩
  let b := fun i => (h i).choose
  let q := fun i => (h i).choose_spec.choose
  have hrow (i) := (h i).choose_spec.choose_spec
  let l := atRow F.L x
  have l₁ : atRow b l = atRow F.left x := funext fun i => (hrow i).1
  have l₂ : atRow q l = atRow F.right x := funext fun i => (hrow i).2.1
  have equal : atRow b w = atRow q w := funext fun i => (hrow i).2.2
  apply instance_of P F rigid K priv mode (escape rigid K mode subset (solved P F x b q))
  · rw [by_substitution]
    let σ := witnesses (d := d) (fun i => lift (w i)) (hole (pos .out))
    have allow : Allowed (T d p) (read d p) σ := by
      apply permitted
      · exact fun _ _ occ => (no_lift _ _ occ).elim
      · intro j occ
        cases (show j = pos (.out : Coord d p) from occ)
        simp [read]
    let e := fun t : Name d p → Tree r => pack P (t (pos .tag)) (F.rows.map (atRow b w))
    let g := J P F x w
    refine ⟨σ,allow,play rigid g e,play_legal rigid g e (by intros; simp_all only [e]),?_⟩
    intro t
    rw [holds_map,ans]
    obtain ⟨hg,he,ht,_⟩ := play_eq rigid g e t
    have col : ns (fun i => (σ i).eval (play rigid g e t)) = w := by
      funext i; simp [ns,σ,witnesses,tuple]
    rw [col]
    simp only [σ,witnesses,tuple,coord_pos,eval,hg,he,ht]
    simp [g,e,equal]
  · let z := tuple (J P F x l) (pack P (a P) (F.rows.map (atRow F.right x)))
      l (a P) x (pack P (a P) (F.rows.map (atRow F.left x)))
    have zx : xs z = x := by funext i; simp [xs,z,tuple]
    have zl : ns z = l := by funext i; simp [ns,z,tuple]
    refine ⟨z,?_,?_⟩
    · rw [ans,zl,l₁,l₂]; simp [z,tuple]
    · rw [pre,zx]; simp [z,tuple,l]
  · intro t ok gate
    obtain ⟨g,hb,hq⟩ := (ans P F x b q _).mp ok
    have eq := recover_guard P (g.symm.trans ((pre P F t).mp gate))
    have tx : xs t = x := funext fun i => (List.map_inj_left.mp eq.1 i (mem_names _)).symm
    have tl : ns t = l := by
      rw [tx] at eq
      exact funext fun i => List.map_inj_left.mp eq.2 i (mem_names _)
    rw [post,tx,tl]
    rw [tl,l₁] at hb
    rw [tl,l₂] at hq
    exact ⟨hb,hq,rfl⟩


include subset in
/-- Restoring the read lets the key build the right observation directly.
    The conclusion itself then works even on a negative source query. -/
theorem open_read : Instance P F rigid K priv mode (fun _ _ => True) := by
  have sol : Solved (embed (conclusion P F)) := by
    apply solved_of P (cs := .out :: .k :: (names p).map .port)
    · simp only [List.nodup_cons,List.mem_cons,List.mem_map]
      exact ⟨by simp,by simp,Clauses.nodup_map (Maximal.Samples.names_nodup _) (by simp)⟩
    · simp [conclusion,embed,embedEq,Eqn.map,head?,port,sub,List.map_map,Function.comp_def]
    intro e m c mc t v same
    have diff : c = .out ∨ c = .k ∨ ∃ i, c = .port i := by simpa [eq_comm] using mc
    have xx : xs t = xs v := by
      funext i; apply same; rcases diff with rfl|rfl|⟨_,rfl⟩ <;> simp
    have tag : t (pos .tag) = v (pos .tag) := by
      apply same; rcases diff with rfl|rfl|⟨_,rfl⟩ <;> simp
    unfold xs at xx
    simp only [conclusion,List.mem_cons,List.mem_map] at m
    rcases m with rfl|rfl|⟨_,_,rfl⟩ <;>
      simp only [eval_wrap,List.map_map,Function.comp_def,eval_sub,data,eval,xx,tag]
  apply instance_of P F rigid K priv mode (escape rigid K mode subset sol)
  · rw [by_substitution]
    let σ := witnesses (fun i => (F.L i).sub data)
      (wrap P (hole (pos .tag)) (F.rows.map fun j => (F.right j).sub data))
    let e := fun t : Name d p → Tree r => pack P (t (pos .tag)) (F.rows.map (atRow F.left (xs t)))
    refine ⟨σ,permitted (fun _ _ _ => trivial) (fun _ _ => trivial),play rigid (a P) e,
      play_legal rigid _ e (by intro t v h z; unfold e; rw [h,z]),?_⟩
    intro t
    obtain ⟨_,he,ht,hx⟩ := play_eq rigid (a P) e t
    rw [holds_map,post]
    have xx : xs (fun i => (σ i).eval (play rigid (a P) e t)) = xs t := by
      rw [← hx]; funext i; simp [xs,σ,witnesses,tuple,data,eval]
    rw [xx]
    unfold xs at hx
    simp only [σ,witnesses,tuple,coord_pos,eval,eval_wrap,eval_sub,data,List.map_map,
      Function.comp_def,he,ht,hx]
    refine ⟨rfl,rfl,?_⟩
    funext i
    simp only [ns,witnesses,tuple,coord_pos,eval_sub,data,eval,hx]; rfl
  · let x := fun _ : Fin d => a P
    let z := tuple (J P F x (atRow F.L x)) (pack P (a P) (F.rows.map (atRow F.right x)))
      (atRow F.L x) (a P) x (pack P (a P) (F.rows.map (atRow F.left x)))
    have zx : xs z = x := by funext i; simp [xs,z,tuple]
    have zl : ns z = atRow F.L x := by funext i; simp [ns,z,tuple]
    refine ⟨z,?_⟩
    rw [pre,post,zx,zl]; simp [z,tuple]
  · exact fun _ h _ => h

end JCA.Designated.Forbidden
