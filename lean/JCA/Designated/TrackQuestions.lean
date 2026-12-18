import JCA.Designated.NativeTracks

namespace JCA.Designated.Tracks
open JCA.Binary (Cover)
open Forbidden
noncomputable section
open Classical

variable {S X : Type} {r : S → Nat} {R : Bool → Rules r}
  (m : Cover (Marker R (Option X))) (v : Cover X) (root : Tree r) (u t : Pattern r X)

abbrev width := (uniqueCover m.both).items.length
abbrev dim := (dataCover v).items.length

def slot (i : Fin (width m)) := (uniqueCover m.both).items.get i

@[simp] theorem slot_number (i) : slot m ((uniqueCover m.both).position i) = i :=
  (uniqueCover m.both).get_position i

def questions : Questions (native R (Option X)) (dim v) (width m) (Ask R X) where
  rows := (requests m v).items
  all := (requests m v).complete
  L i := encodeB R (dataCover v).position (column t (slot m i))
  left j := encodeB R (dataCover v).position (ask root u t j).1
  right j := encodeB R (dataCover v).position (ask root u t j).2

def readData (x : Fin (dim v) → Tree (native R (Option X))) :=
  fun i => raw (x ((dataCover v).position i))

theorem read_column (x : Fin (dim v) → Tree (native R (Option X))) (i) :
    raw ((questions m v root u t).L i |>.eval x) =
    left (endpoint (datum (readData v x)) t) (slot m i) := by
  simp only [questions,clean_eval,trim_col,col_eval]; rfl

theorem observed_iff : Observed (questions m v root u t) ↔ Asked root u t R := by
  constructor
  · rintro ⟨x,w,h⟩
    let W := fun i => raw (w ((uniqueCover m.both).position i))
    refine ⟨readData v x,W,?_⟩
    intro j
    obtain ⟨b,q,hb,hq,e⟩ := h j
    let F := questions m v root u t
    let L := left (endpoint (datum (readData v x)) t) (R := R)
    have col (i) : L (slot m i) = raw (atRow F.L x i) := (read_column m v root u t x i).symm
    have other (i) : W (slot m i) = raw (w i) := by
      unfold W slot; rw [position_get]
    refine ⟨backB (slot m) b,backB (slot m) q,?_,?_,?_⟩
    · rw [back_eval col,hb]
      simp only [questions,clean_eval,(trim_ask root u t j).1]; rfl
    · rw [back_eval col,hq]
      simp only [questions,clean_eval,(trim_ask root u t j).2]; rfl
    · rw [back_eval other,back_eval other,e]
  · rintro ⟨x,w,h⟩
    let X₀ := fun i => encodeRaw R (x ((dataCover v).items.get i))
    let W := fun i => encodeRaw R (w (slot m i))
    have data (i) : X₀ ((dataCover v).position i) = encodeRaw R (x i) := by simp only [X₀,Cover.get_position]
    let n := (uniqueCover m.both).position
    have col (i) : atRow (questions m v root u t).L X₀ (n i) =
        encodeRaw R (left (endpoint (datum x) t) i) := by
      simp only [atRow,questions,n,slot_number,encode_eval data,col_eval]
    have other (i) : W (n i) = encodeRaw R (w i) := by simp [W,n]
    refine ⟨X₀,W,?_⟩
    intro j
    obtain ⟨b,q,hb,hq,e⟩ := h j
    refine ⟨encodeB R n b,encodeB R n q,?_,?_,?_⟩
    · rw [encode_eval col,hb]; exact (encode_eval data _).symm
    · rw [encode_eval col,hq]; exact (encode_eval data _).symm
    · rw [encode_eval other,encode_eval other,e]

theorem left_root (i) :
    ∃ g args, (questions m v root u t).L i = Pattern.node (.inr g) args := by
  change ∃ g args, encodeB R (dataCover v).position (column t (slot m i)) = Pattern.node (.inr g) args
  rcases slot m i with ⟨⟨⟨c,d,k⟩,h⟩,b⟩
  cases k with
  | change x y => cases x; cases y; cases b <;> exact ⟨_,_,rfl⟩
  | _ => cases b <;> exact ⟨_,_,rfl⟩

def markerTerm {Y : Type} (k : Marker R (Option X)) : Pattern (native R (Option X)) Y :=
  .node (.inl k) Fin.elim0

theorem probe_pair (i : Fin (width m)) :
    let F := questions m v root u t
    F.left (.probe (slot m i)) = F.L i ∧
    F.right (.probe (slot m i)) = markerTerm (slot m i).1 := by
  refine ⟨rfl,?_⟩
  let k := (slot m i).1
  change Pattern.lift (encodeRaw R (Raw.mark k.val.src k.val.dst k.val.stamp)) = markerTerm k
  rw [encodeRaw,dif_pos k.property,Pattern.lift,markerTerm]
  congr 1; funext j; exact Fin.elim0 j

theorem unique_pair (x : Fin (dim v) → Tree (native R (Option X))) (i j)
    (l : atRow (questions m v root u t).L x i = atRow (questions m v root u t).L x j)
    (h : (slot m i).1 = (slot m j).1) : i = j := by
  have e := congrArg raw l
  unfold atRow at e
  rw [read_column,read_column] at e
  have eq := distinct_probes _ _ _ e (by unfold right; rw [h])
  have z := congrArg (uniqueCover m.both).position eq
  unfold slot at z
  rwa [position_get,position_get] at z

end
end JCA.Designated.Tracks
