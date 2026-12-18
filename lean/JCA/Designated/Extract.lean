import JCA.Designated.Forbidden

namespace JCA.Designated.Forbidden
open Pattern Certificate Branching Ports

variable {S I : Type} {r : S → Nat} {d p : Nat} (P : Padding r)

abbrev Public (d p : Nat) := Var (size d p) Empty
def var (c : Coord d p) : Public d p := .inl (pos c)

@[simp] theorem var_eq {c t : Coord d p} : var c = var t ↔ c = t := by simp [var]

theorem cases_var {M : Public d p → Prop} (x : Public d p) (h : ∀ c, M (var c)) : M x := by
  cases x with
  | inl i => exact by_coord (M := fun j => M (.inl j)) i h
  | inr b => exact nomatch b

def Tagged (patt : Pattern r (Public d p)) :=
  ∃ args, patt = node P.f args ∧ args P.first = hole (var .tag)

variable {W : Mask (size d p)} {priv : Mask (size d p)}
    {w : Witness r (size d p) Empty} {G : Public d p → Pattern r (Public d p)}

theorem key_copies (dataU : ∀ i, W (pos (.data i))) (legal : Permitted (T d p) (reads (read d p) priv) w)
    (play : (leading W).Strategy G)
    (tag : Tagged P (values (T d p) w G (var .k)))
    (out : Tagged P (G (var .out))) :
    values (T d p) w G (var .k) = G (var .out) := by
  have early (x) (h : occurs (var .tag) (G x)) : x = var .tag ∨ x = var .out := by
    by_cases u : (leading W).source x
    · rw [play.1 x u] at h
      exact .inl (Eq.symm h)
    have later := (play.2 x u _ h).2
    revert h later u
    apply cases_var x
    intro c occ nu gt
    cases c <;> simp [leading,var,pos,Fin.lt_def] at gt ⊢ <;> try omega
    exact (nu (dataU _)).elim
  have isKey : T d p (pos .k) := by simp [T,pos]; omega
  have kvalue : values (T d p) w G (var .k) = (w (pos .k)).sub G :=
    by simp only [values,var,replace,if_pos isKey]
  rw [kvalue] at tag ⊢
  obtain ⟨args,eq,first⟩ := tag
  have notTag : ¬ occurs (var .tag) (w (pos .k)) :=
    fun o => legal _ isKey _ o ⟨rfl,rfl⟩
  cases e : w (pos .k) with
  | hole x =>
    rw [e,sub] at eq
    have occ : occurs (var .tag) (G x) := by rw [eq]; exact ⟨P.first,by rw [first]; rfl⟩
    rcases early x occ with same|same
    · exact (notTag (by rw [e,same]; rfl)).elim
    · rw [same,sub]
  | node g xs =>
    rw [e,sub] at eq
    cases (node.inj eq).1
    have child := (congrFun (eq_of_heq (node.inj eq).2) P.first).trans first
    cases h : xs P.first with
    | node => rw [h,sub] at child; cases child
    | hole x =>
      rw [h,sub] at child
      rcases early x (by rw [child]; rfl) with same|same
      · exact (notTag (by rw [e]; exact ⟨P.first,by rw [h,same]; rfl⟩)).elim
      · obtain ⟨_,o,_⟩ := out
        rw [same,o] at child
        cases child

variable (F : Questions r d p I)

def abstractPort (θ : Public d p → Tree r) (x : Public d p) : Pattern r (Fin p) :=
  match coord (unwrap x) with
  | .port i => hole i
  | _ => lift (θ x)

theorem abstract_eval (θ : Public d p → Tree r) (b : Pattern r (Public d p)) :
    (b.sub (abstractPort θ)).eval (fun i => θ (var (.port i))) = b.eval θ := by
  rw [eval_sub]
  apply congr_eval
  intro x _
  apply cases_var x
  intro c
  cases c <;> simp [abstractPort,unwrap,var,eval]

theorem second_eval {θ τ : Public d p → Tree r}
    {μ : Public d p → Pattern r (Public d p)} {y : Public d p}
    (idem : (μ y).sub μ = μ y) (small : ((μ y).eval θ).nodes < (θ (var .g)).nodes)
    (out : ∀ z, μ (var .out) ≠ hole z) (key : ∀ z, μ (var .k) ≠ hole z)
    (tag : τ (var .tag) = θ (var .tag)) (data : ∀ i, τ (var (.data i)) = θ (var (.data i)))
    {b} (subterm : ∀ z, occurs z b → occurs z (μ y)) :
    (b.sub (abstractPort θ)).eval (fun i => τ (var (.port i))) = b.eval τ := by
  rw [eval_sub]
  apply congr_eval
  intro z occ
  have o := subterm z occ
  have free := residual o idem
  have le := occurs_size o θ
  revert free le
  apply cases_var z
  intro c fixed bound
  cases c with
  | g => exact (Nat.not_le_of_lt small bound).elim
  | k => exact (key _ fixed).elim
  | out => exact (out _ fixed).elim
  | port => simp [abstractPort,unwrap,var,eval]
  | tag => simp [abstractPort,unwrap,var]; exact tag.symm
  | data i => simp [abstractPort,unwrap,var]; exact (data i).symm


theorem extract (dataU : ∀ i, W (pos (.data i))) (tagU : W (pos .tag))
    {A : Matrix r (size d p) Empty} (lead : Leading W (T d p) (reads (read d p) priv) A)
    (active : ∃ t, projects A t ∧ Holds (premise P F) t)
    (rel : ∀ t, projects A t → Holds (premise P F) t → Holds (conclusion P F) t) :
    Observed F := by
  classical
  obtain ⟨t,⟨β,sat⟩,ok⟩ := active
  obtain ⟨μ,mgu⟩ := mgu_of_holds sat
  have win := leading_trailing P.alphabet lead
  let base := Sum.elim t β
  have old : μRows μ base = t := funext fun i => congrFun (mgu.ground sat) (.inl i)
  have keep : retained W (T d p) (pos .tag) := ⟨tagU,by simp [T,pos]⟩
  rw [← old] at ok
  obtain ⟨u,tag,free⟩ := vary_tag P.alphabet win mgu keep (inside P F dataU) ok
  let ρ := fun c x => if x = u then c else base x
  have v : Variation ρ u := ⟨fun _ => if_pos rfl, fun _ ne _ _ => (if_neg ne).trans (if_neg ne).symm⟩
  let row := fun c => μRows μ (ρ c)
  have ht (c) : row c (pos .tag) = c := by simp only [row,μRows,tag,eval,v.tag]
  have prior (c) : Holds (premise P F) (row c) := free _ (fun _ ne => (if_neg ne).symm)
  have solved (c) : Holds A (fun z => (μ z).eval (ρ c)) := mgu.unifies.instances _
  have dataSame (c) : xs (row c) = xs t := by
    rw [← old]
    funext i
    have src : retained W (T d p) (pos (.data i)) := ⟨dataU i,by simp [T,pos]; omega⟩
    obtain ⟨z,h,_⟩ := Information.necessary P.alphabet mgu win (.inl _) src
    have ne : z ≠ u := by
      rintro rfl
      obtain ⟨_,e,uniq,_⟩ := Information.necessary P.alphabet mgu win (.inl _) keep
      have same := uniq (.inl _) src (h.trans (tag.symm.trans e))
      simp at same
    simp only [xs,row,μRows,h,eval,ρ,if_neg ne]
  have showRow (c) :
      row c (pos .out) = pack P c (F.rows.map (atRow F.left (xs t))) ∧
      row c (pos .k) = pack P c (F.rows.map (atRow F.right (xs t))) ∧
      ns (row c) = atRow F.L (xs t) := by
    have proj : projects A (row c) := by
      refine ⟨Empty.elim,?_⟩
      have e : Sum.elim (row c) (Empty.elim : Empty → Tree r) = fun z => (μ z).eval (ρ c) := by
        funext z; cases z with
        | inl => rfl
        | inr x => cases x
      rw [e]; exact solved _
    simpa only [ht,dataSame] using (post P F _).mp (rel _ proj (prior c))
  let θ := fun z => (μ z).eval (ρ (a P))
  have atA : ∀ z, μ z = hole z → θ z = ρ (a P) z := by
    intro z h; simp only [θ,h,eval]
  have small (z) : (μ z).eval θ = θ z := congrFun (mgu.ground (solved (a P))) z
  have big := (pre P F _).mp (prior (a P))
  rw [dataSame] at big
  have bounds := proper P ((names d).map (xs t)) ((names p).map (atRow F.L (xs t)))
    (F.rows.map (atRow F.left (xs t))) (F.rows.map (atRow F.right (xs t)))
  rw [← (showRow _).1,← (showRow _).2.1] at bounds
  unfold J at big
  rw [← big] at bounds
  obtain ⟨w,G,allow,play,unif⟩ := (leading_generic _ _ _ _ P.alphabet).mp lead
  let V := values (T d p) w G
  have fixed (i) (src : retained W (T d p) i) : V (.inl i) = hole (.inl i) := by
    simp only [V,values,replace,if_neg src.2,sub,play.1 (.inl i) src.1]
  have letterV : V u = hole (var .tag) := by
    have e := mgu.factors unif (.inl (pos .tag))
    rw [tag,sub] at e
    exact e.trans (fixed _ keep)
  have liftTag (i) {ys} (e : ∀ c, row c (pos i) = pack P c ys) :
      Tagged P (V (var i)) ∧ ∀ z, μ (var i) ≠ hole z := by
    obtain ⟨args,h,first⟩ := exposed P v (p := μ (var i)) e
    constructor
    · rw [show V (var i) = (μ (var i)).sub V from (mgu.factors unif _).symm,h,sub]
      exact ⟨_,rfl,by rw [first,sub,letterV]⟩
    · intro z; rw [h]; intro b; cases b
  obtain ⟨key,kNode⟩ := liftTag .k (fun c => (showRow c).2.1)
  obtain ⟨out,eNode⟩ := liftTag .out (fun c => (showRow c).1)
  have outV : V (var .out) = G (var .out) := by
    have no : ¬ T d p (pos .out) := by simp [T,pos]; omega
    simp only [V,values,var,replace,if_neg no,sub]
  rw [outV] at out
  have eq : V (var .out) = V (var .k) :=
    outV.trans (key_copies P dataU allow play key out).symm
  let τ := fun z => (V z).eval θ
  have value (z) : (μ z).eval τ = τ z := by
    rw [show τ = fun x => (V x).eval θ from rfl,← eval_sub,
      show (μ z).sub V = V z from mgu.factors unif z]
  have equal : (μ (var .out)).eval τ = (μ (var .k)).eval τ := by
    rw [value,value]; exact congrArg (eval θ) eq
  have tx : ∀ i, τ (var (.data i)) = θ (var (.data i)) := by
    intro i; unfold τ var
    rw [fixed _ ⟨dataU i,by simp [T,pos]; omega⟩,eval]
  have tr : τ (var .tag) = θ (var .tag) := by unfold τ var; rw [fixed _ keep,eval]
  refine ⟨xs t,fun i => τ (var (.port i)),?_⟩
  intro i
  obtain ⟨b,q,l,h,same,bo,qo⟩ := payload P v (s := atRow F.left (xs t))
    (v := atRow F.right (xs t)) (fun c => (showRow c).1) (fun c => (showRow c).2.1) equal (F.all i)
  have ordinary (z) {b} (o : ∀ j, occurs j b → occurs j (μ z)) :
      (b.sub (abstractPort θ)).eval (atRow F.L (xs t)) = b.eval (ρ (a P)) := by
    rw [← (showRow (a P)).2.2]
    exact (abstract_eval θ b).trans (congr_eval b fun j hj => atA j (residual (o j hj) (mgu.idempotent z)))
  exact ⟨_,_,(ordinary _ bo).trans l,(ordinary _ qo).trans h,
    (second_eval (mgu.idempotent (var .out)) (θ := θ) (by rw [small]; exact bounds.1) eNode kNode tr tx bo).trans
      (same.trans (second_eval (mgu.idempotent (var .k)) (θ := θ) (by rw [small]; exact bounds.2) eNode kNode tr tx qo).symm)⟩

end JCA.Designated.Forbidden
