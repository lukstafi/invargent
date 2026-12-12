import JCA.RationalTrees.Relation

namespace JCA.RationalTrees

variable {X : Type} {x y : T X} {tr : Monitor X → Trace X}

inductive Colour (X : Type) where
  | base
  | own (m : Monitor X) (b : Bool) (i : Idx)

def lit : Colour X → T X
  | .base => atom
  | .own m b i => leaf m b i

theorem lit_inj {a b : Colour X} (e : lit a = lit b) : a = b := by
  have h := headEq e
  cases a <;> cases b <;> simp [lit,atom,leaf] at h ⊢
  exact h

theorem lit_ne_fork {a : Colour X} : lit a ≠ fork x y := by
  intro e
  have h := headEq e
  cases a <;> cases h

/-- A finite binary datum with the given allowed leaf colours. -/
inductive Over (P : Colour X → Prop) : T X → Prop where
  | single (a : Colour X) : P a → Over P (lit a)
  | both {l r} : Over P l → Over P r → Over P (fork l r)

namespace Over
variable {P U : Colour X → Prop} {a : Colour X}

theorem at_lit (h : Over P (lit a)) : P a := by
  generalize e : lit a = u at h
  cases h with
  | single b ok => exact (lit_inj e).symm ▸ ok
  | both => exact (lit_ne_fork e).elim

theorem at_fork (h : Over P (fork x y)) : Over P x ∧ Over P y := by
  generalize e : fork x y = u at h
  cases h with
  | single => exact (lit_ne_fork e.symm).elim
  | both hl hr =>
    obtain ⟨rfl,rfl⟩ := fork_inj e
    exact ⟨hl,hr⟩

theorem meet {V : Colour X → Prop} (h : Over P x) (k : Over U x)
    (f : ∀ a, P a → U a → V a) : Over V x := by
  induction h with
  | single a p => exact .single a (f a p k.at_lit)
  | both _ _ hl hr => exact .both (hl k.at_fork.1) (hr k.at_fork.2)

theorem excludes (h : Over P x) (no : ¬ P .base) : ¬ HasAtom x := by
  intro has
  induction has with
  | atom => exact no (at_lit (a := .base) h)
  | left _ ih => exact ih h.at_fork.1
  | right _ ih => exact ih h.at_fork.2

theorem head (h : Over P x) :
    x.val [] = some .fork ∨ ∃ c, x = lit c ∧ P c := by
  cases h with
  | single c p => exact .inr ⟨c,rfl,p⟩
  | both => exact .inl rfl

end Over

theorem old_atom : Old (atom : T X) := by
  refine ⟨.node false (fun i => nomatch i),?_⟩
  rw [RationalTransfer.embed,atom]
  apply congrArg
  funext i; exact nomatch i

theorem old_fork (h : Old x) (k : Old y) : Old (fork x y) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  refine ⟨.node true (fun i => if i.val = 0 then l else r),?_⟩
  rw [RationalTransfer.embed,fork]
  apply congrArg
  funext i
  change (if i.val = 0 then _ else _) =
    RationalTransfer.embed original original_rank (if i.val = 0 then l else r)
  split <;> rfl

theorem Over.old (h : Over (· = .base) x) : Old x := by
  induction h with
  | single a e => cases e; exact old_atom
  | both _ _ hl hr => exact old_fork hl hr

def Pure (m : Monitor X) (b : Bool) (i : Idx) := Over (· = .own m b i)

def Palette (m : Monitor X) (b : Bool) (i : Idx) (c : Colour X) :=
  c = .own m b i ∨ (∃ j, next b i j ∧ c = .own m (!b) j) ∨
    (b = true ∧ bridge i ∧ c = .base)

theorem pure_leaf (m : Monitor X) (b i) : Pure m b i (leaf m b i) :=
  .single (.own m b i) rfl

theorem pure_ne {m : Monitor X} {b : Bool} {i : Idx} (h : Pure m b i x) :
    x.val [] = some .fork ∨ x.val [] = some (.payload m b i) := by
  rcases Over.head h with e | ⟨_,rfl,rfl⟩
  · exact .inl e
  · exact .inr rfl

theorem pure_eq {m n : Monitor X} {b u : Bool} {i j : Idx} (h : Pure m b i (leaf n u j)) :
    n = m ∧ u = b ∧ j = i :=
  Colour.own.inj (Over.at_lit (a := .own n u j) h)

end JCA.RationalTrees

namespace JCA.RationalTrees
variable {X : Type} {m : Monitor X} {b : Bool} {i : Idx}
    {x y : T X} {tr : Monitor X → Trace X}

private theorem impossible {g : Letter X} {xs : Fin (arity g) → T X}
    (ok : Pure m b i (.node g xs)) (nf : g ≠ .fork)
    (np : g ≠ .payload m b i) : False :=
  (pure_ne ok).elim (fun h => nf (Option.some.inj h)) (fun h => np (Option.some.inj h))

private theorem matched_payload (h : Matched tr x y) (ok : Pure m b i x) :
    Over (Palette m b i) y := by
  rcases h with old | ⟨n,p,normal|rev⟩
  · exact ((Over.excludes ok (by simp)) old.1).elim
  · have ex := (Prod.mk.inj normal)
    clear normal
    cases p with
    | tag | clock | cross | stop =>
      rw [ex.1] at ok
      exact (impossible ok (by simp [localPair,tag,zero,atom,nil])
        (by simp [localPair,tag,zero,atom,nil])).elim
    | payload a c adj =>
      simp only [localPair] at ex
      rw [ex.1] at ok
      obtain ⟨rfl,rfl,rfl⟩ := pure_eq ok
      rw [ex.2]
      exact .single (.own _ true _) (.inr (.inl ⟨_,adj,rfl⟩))
    | grow a c up =>
      simp only [localPair] at ex
      rw [ex.1] at ok
      obtain ⟨rfl,rfl,rfl⟩ := pure_eq ok
      rw [ex.2]
      have leafOk : Over (Palette n false a) (leaf n true c) :=
        .single (.own _ true _) (.inr (.inl ⟨c,Or.inl up,rfl⟩))
      exact .both leafOk leafOk
  · have ex := Prod.mk.inj rev
    clear rev
    cases p with
    | tag | stop =>
      rw [ex.2] at ok
      exact (impossible ok (by simp [localPair,tag,cons]) (by simp [localPair,tag,cons])).elim
    | clock a c adj =>
      simp only [localPair] at ex
      rw [ex.2] at ok
      split at ok <;> exact (impossible ok (by simp [tick,zero]) (by simp [tick,zero])).elim
    | payload a c adj =>
      simp only [localPair] at ex
      rw [ex.2] at ok
      obtain ⟨rfl,rfl,rfl⟩ := pure_eq ok
      rw [ex.1]
      exact .single (.own _ false _) (.inr (.inl ⟨_,adj,rfl⟩))
    | grow a c up =>
      simp only [localPair] at ex
      rw [ex.2] at ok
      obtain ⟨rfl,rfl,rfl⟩ := pure_eq (Over.at_fork ok).1
      rw [ex.1]
      exact .single (.own _ false _) (.inr (.inl ⟨a,Or.inl up,rfl⟩))
    | cross c br =>
      simp only [localPair] at ex
      rw [ex.2] at ok
      obtain ⟨rfl,rfl,rfl⟩ := pure_eq ok
      rw [ex.1]
      exact .single .base (.inr (.inr ⟨rfl,br,rfl⟩))

theorem payload_step (h : Related tr x y) (ok : Pure m b i x) :
    Over (Palette m b i) y := by
  induction ok generalizing y with
  | single c e =>
    cases e
    rcases h.nullary rfl with slot | rfl
    · exact matched_payload slot (pure_leaf ..)
    · exact .single (.own m b i) (.inl rfl)
  | both l r ih jh =>
    rcases h.node with slot | ⟨ys,rfl,each⟩
    · exact matched_payload slot (.both l r)
    · rw [fork_eta]
      exact .both (ih (each ⟨0,by simp [arity]⟩)) (jh (each ⟨1,by simp [arity]⟩))

end JCA.RationalTrees

namespace JCA.RationalTrees
variable {X : Type} {m n : Monitor X} {b : Bool} {i j k : Idx}
    {x y z : T X} {tr : Monitor X → Trace X}

theorem palette_unique (ne : i ≠ k)
    (common : ∀ a, next b i a → next b k a → a = j)
    (closed : b = true → ¬ bridge k) (c : Colour X)
    (first : Palette m b i c) (second : Palette m b k c) :
    c = .own m (!b) j := by
  rcases first with rfl | ⟨a,fa,rfl⟩ | ⟨_,_,rfl⟩
  · rcases second with e | ⟨_,_,e⟩ | ⟨_,_,e⟩
    · exact (ne (Colour.own.inj e).2.2).elim
    · exact ((Bool.eq_not_self _).mp (Colour.own.inj e).2.1).elim
    · contradiction
  · rcases second with e | ⟨u,su,e⟩ | ⟨_,_,e⟩
    · exact ((Bool.not_eq_self _).mp (Colour.own.inj e).2.1).elim
    · have eq := (Colour.own.inj e).2.2
      subst u
      rw [common a fa su]
    · contradiction
  · rcases second with e | ⟨_,_,e⟩ | ⟨t,br,_⟩
    · contradiction
    · contradiction
    · exact (closed t br).elim

theorem payload_pair (ne : i ≠ k)
    (common : ∀ a, next b i a → next b k a → a = j)
    (closed : b = true → ¬ bridge k)
    (first : Pure m b i x) (second : Pure m b k y)
    (u : Related tr x z) (v : Related tr y z) : Pure m (!b) j z :=
  (payload_step u first).meet (payload_step v second) (palette_unique ne common closed)

theorem palette_twins (diff : m ≠ n)
    (p : Over (Palette m true i) x) (q : Over (Palette n true j) x) : Old x := by
  apply Over.old
  apply p.meet q
  intro c a d
  rcases a with rfl | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · rcases d with e | ⟨_,_,e⟩ | ⟨_,_,e⟩
    · exact (diff (Colour.own.inj e).1).elim
    · exact (diff (Colour.own.inj e).1).elim
    · contradiction
  · rcases d with e | ⟨_,_,e⟩ | ⟨_,_,e⟩
    · exact (diff (Colour.own.inj e).1).elim
    · exact (diff (Colour.own.inj e).1).elim
    · contradiction
  · rfl

end JCA.RationalTrees
