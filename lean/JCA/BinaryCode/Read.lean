import JCA.BinaryCode.Wrapper
import JCA.BinaryCode.Parse.Pack
import JCA.BinaryCode.Branch

namespace JCA.BinaryCode.Code
open RationalReplay

variable {S Q : Type} {r : S → Nat} (K : Code r)

/-- The last mode looks for a pair of a label and an argument list.
    Return a nullary default whenever an observation fails. -/
noncomputable def readBody (x : B) : Branch r B :=
  match split x with
  | none => K.fallback K.size
  | some (tag,payload) =>
    match K.identify (fun k => labelAt k tag) with
    | none => K.fallback K.size
    | some f =>
      match unpack (r f) payload with
      | none => K.fallback K.size
      | some xs => ⟨f,xs⟩

theorem readBody_body (f : S) (xs : Fin (r f) → B) :
    K.readBody (K.body bin f xs) = ⟨f,xs⟩ := by
  simp [readBody,body,identify_tag]

theorem readBody_below (x : B) : Below x (K.readBody x) := by
  rw [readBody]
  split
  · exact K.below_fallback _ _
  · rename_i tag payload eq
    split
    · exact K.below_fallback _ _
    · split
      · exact K.below_fallback _ _
      · rename_i xs h
        exact fun i => .trans (unpack_desc h i) (split_desc eq).2

theorem readBody_sync {l u : Q → B} (ok : Safe l u) {x y : B}
    (h : Generated l u x y) :
    Paired (Generated l u) (K.readBody x) (K.readBody y) := by
  rw [readBody,readBody]
  rcases split_sync ok h with ⟨a,b⟩ | ⟨s,v,t,w,a,b,eq,more⟩
  · rw [a,b]; exact K.paired_fallback _ _
  · have same : (fun k => labelAt k s) = fun k => labelAt k t :=
      funext (fun k => propext (label_sync ok eq k))
    rw [a,b]
    simp only [same]
    cases e : K.identify (fun k => labelAt k t) with
    | none => exact K.paired_fallback _ _
    | some f =>
      rcases unpack_sync ok more (r f) with ⟨c,d⟩ | ⟨xs,ys,c,d,g⟩
      · simp only [c,d]; exact K.paired_fallback _ _
      · simp only [c,d]; exact .node f xs ys g

/-- The header of a wrapper selects a single mode. A mismatch stops
    immediately, without inspecting the subtree below it. -/
noncomputable def scan (k : Nat) : Nat → B → Branch r B
  | 0, x => K.readBody x
  | n+1, x =>
    match peel k x with
    | none => K.fallback k
    | some t => scan (k+1) n t

theorem scan_below (k n : Nat) (x : B) : Below x (K.scan k n x) := by
  induction n generalizing k x with
  | zero => exact K.readBody_below _
  | succ n ih =>
    rw [scan]
    split
    · exact K.below_fallback _ _
    · rename_i t eq
      exact (ih _ t).up (peel_desc eq)

theorem scan_wrap (k n m : Nat) (x : B) (le : m ≤ n) :
    K.scan k n (bin.wrap k m x) = K.scan (k+m) (n-m) x := by
  induction m generalizing k n with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Ops.wrap,scan,peel_layer,if_pos rfl]
      simp only
      rw [ih _ _ (by omega),show k+1+m = k+(m+1) by omega,Nat.succ_sub_succ_eq_sub]

theorem scan_body (k : Nat) (f : S) (xs : Fin (r f) → B) :
    K.scan k (K.size-k) (bin.wrap k (K.size-k) (K.body bin f xs)) = ⟨f,xs⟩ := by
  rw [scan_wrap _ _ _ _ _ (Nat.le_refl _),Nat.sub_self,scan,readBody_body]

theorem scan_atom (k n : Nat) (endAt : k+n = K.size) :
    K.scan k n bin.atom = K.fallback k := by
  cases n with
  | zero =>
    have eq : k = K.size := endAt
    simp [scan,readBody,eq]
  | succ => simp [scan]

noncomputable def decoder : Decoder bit r where
  step := K.scan 0 K.size
  below := K.scan_below 0 K.size

noncomputable def decode : B → Rational.Tree r := K.decoder.decode

theorem decode_eq (x : B) :
    K.decode x = render K.decode (K.scan 0 K.size x) := K.decoder.unfold x

theorem decode_node (f : S) (args : Fin (r f) → B) :
    K.decode (K.node bin f args) = Rational.Tree.node f (fun i => K.decode (args i)) := by
  rw [decode_eq,node]
  split
  · rename_i h
    have le := Nat.le_of_lt (K.small f)
    rw [K.scan_wrap _ _ _ _ le,Nat.zero_add,K.scan_atom _ _ (Nat.add_sub_of_le le),
      K.fallback_tag h]
    exact render_leaf _ _ _ _
  · rw [show K.scan 0 K.size (bin.wrap 0 K.size (K.body bin f args)) = ⟨f,args⟩ from
        K.scan_body 0 f args]
    rfl

end JCA.BinaryCode.Code
