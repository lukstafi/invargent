import JCA.Designated.Contextual
import JCA.Decision.Graph

namespace JCA.Designated.Tracks
open Raw

variable {S B X Y : Type} {rank : S → Nat}

theorem onto {f : X → X} (inj : ∀ x y, f x = f y → x = y)
    (tag : X → Y) (xs : List Y) (all : ∀ x, tag x ∈ xs)
    (unique : ∀ x y, tag x = tag y → x = y) : ∀ y, ∃ x, f x = y := by
  classical
  let decode (y) := if h : ∃ x, tag x = y then some h.choose else none
  let names := Decision.distinct (xs.filterMap decode)
  have full (x : X) : x ∈ names := by
    have h : ∃ u, tag u = tag x := ⟨x,rfl⟩
    exact (Decision.mem_distinct ..).mpr (List.mem_filterMap.mpr
      ⟨tag x,all x,(dif_pos h).trans (congrArg some (unique _ _ h.choose_spec))⟩)
  have nd : names.Nodup := Decision.distinct_nodup _
  intro y
  apply Classical.byContradiction
  intro no
  have impossible : (y :: names.map f).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,List.pairwise_map.mpr (nd.imp fun h e => h (inj _ _ e))⟩
    intro mem
    obtain ⟨x,_,e⟩ := List.mem_map.mp mem
    exact no ⟨x,e⟩
  have le := Decision.minimal (ys := names) impossible (fun x _ => full x)
  simp at le
  omega

variable {R : Bool → Rules rank} {goal : B → Shade → Raw rank B}

/-- The second observation may depend on all the ports. Only the
    marker-valued probes are forced to be constant. -/
theorem literal_probe (q : Body rank B (Slot R B)) (s : Slot R B)
    (hit : readAt (left goal) q = right s) (v : Slot R B → Raw rank B) :
    readAt v q = right s := by
  cases q with
  | quote => exact hit
  | port i => exact (separates goal i _ _ _ hit).elim
  | ctor | cell => cases hit

theorem left_probe (p : Body rank B (Slot R B)) (s : Slot R B)
    (hit : readAt (left goal) p = left goal s) (v : Slot R B → Raw rank B)
    (mark : readAt v p = right s) :
    ∃ j, left goal j = left goal s ∧ v j = right s := by
  cases p with
  | quote => exact (separates goal s _ _ _ (hit.symm.trans mark)).elim
  | port i => exact ⟨i,hit,mark⟩
  | ctor | cell => cases mark

def Probes (goal : B → Shade → Raw rank B) (v : Slot R B → Raw rank B) :=
  ∀ s : Slot R B, ∃ p q : Body rank B (Slot R B),
    readAt (left goal) p = left goal s ∧ readAt (left goal) q = right s ∧ readAt v p = readAt v q

theorem permutation {v : Slot R B → Raw rank B} (h : Probes goal v)
    (keys : List (Key rank B × Bool)) (all : ∀ s : Slot R B, code s ∈ keys) :
    ∃ σ : Slot R B → Slot R B, ∀ j, left goal (σ j) = left goal j ∧ right (σ j) = v j := by
  have matchSlot (s : Slot R B) : ∃ j, left goal j = left goal s ∧ v j = right s := by
    obtain ⟨p,q,x,y,e⟩ := h s
    exact left_probe p s x v (e.trans (literal_probe q s y v))
  let f := fun s => (matchSlot s).choose
  have atF (s) : left goal (f s) = left goal s ∧ v (f s) = right s := (matchSlot s).choose_spec
  have inject (s t) (e : f s = f t) : s = t := by
    apply distinct_probes goal
    · rw [← (atF s).1,← (atF t).1,e]
    · rw [← (atF s).2,← (atF t).2,e]
  have inv := onto inject code keys all (fun _ _ => injective)
  refine ⟨fun j => (inv j).choose,fun j => ?_⟩
  have hit := atF (inv j).choose
  rw [(inv j).choose_spec] at hit
  exact ⟨hit.1.symm,hit.2.symm⟩

def rename (f : X → Y) : Body rank B X → Body rank B Y
  | .quote u => .quote u
  | .port x => .port (f x)
  | .ctor g t xs => .ctor g (rename f t) (fun i => rename f (xs i))
  | .cell b u x t => .cell b (rename f u) (rename f x) (rename f t)

theorem rename_eval {f : X → Y} {v : X → Raw rank B} {w : Y → Raw rank B}
    (e : ∀ x, w (f x) = v x) (p : Body rank B X) :
    readAt w (rename f p) = readAt v p := by
  induction p with
  | quote => rfl
  | port i => exact e i
  | ctor g t xs h ih => rw [rename,readAt,readAt,h]; exact congrArg _ (funext ih)
  | cell _ _ _ _ a b c => rw [rename,readAt,readAt,a,b,c]

def Pair (goal : B → Shade → Raw rank B) (v : Slot R B → Raw rank B) (s t : Raw rank B) :=
  ∃ p q : Body rank B (Slot R B),
    readAt (left goal) p = s ∧ readAt (left goal) q = t ∧ readAt v p = readAt v q

theorem pair_compare {v : Slot R B → Raw rank B} {σ : Slot R B → Slot R B}
    (perm : ∀ j, left goal (σ j) = left goal j ∧ right (σ j) = v j)
    {s t} (h : Pair goal v s t) : Compares R goal s t := by
  obtain ⟨p,q,a,b,c⟩ := h
  exact ⟨rename σ p,rename σ q,(rename_eval (fun j => (perm j).1) p).trans a,
    (rename_eval (fun j => (perm j).1) q).trans b,
    (rename_eval (fun j => (perm j).2) p).trans
      (c.trans (rename_eval (fun j => (perm j).2) q).symm)⟩

end JCA.Designated.Tracks
