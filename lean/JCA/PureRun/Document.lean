import JCA.PureRun.Prefix

namespace JCA.PureRun.Flat
open PurePin (Edges terms)
open GroundPin renaming Alphabet → Kit
open Pattern LinearExamples
variable {S : Type} {rank : S → Nat} (A : Kit rank)

/-- The sample contains only the constructor strings. There are no
    heights or shared pointers in this format. -/
structure Document (S : Type) where
  d : Edges Nat
  c : Edges Nat
  words : List (List S)
deriving Repr, DecidableEq

def encode (p : Packet) : Document S :=
  ⟨p.d,p.c,p.labels.map (preorder ∘ A.spine)⟩

/-- Valid variable indices and a ground reading of every word.
    The signature is fixed, but the decoding is independent of the
    distinguished spine constructor, argument and base. -/
def Document.Yes (d : Document S) (rank : S → Nat) :=
  ∃ (n : Nat) (pre post : Edges (Fin n)) (v : Fin n → Tree rank),
    d.d = pre.map (rename Fin.val) ∧ d.c = post.map (rename Fin.val) ∧
    d.words = List.ofFn (preorder ∘ v) ∧
    Plain (terms rank pre) (terms rank post) [fun x => (lift (v x) : Pattern rank Empty)]

theorem words (p : Packet) :
    (encode A p).words = List.ofFn (preorder ∘ (A.spine ∘ p.height)) := by
  apply List.ext_getElem
  · simp only [encode,Packet.width,List.length_map,List.length_ofFn]
  · intro i _ _
    simp only [encode,List.getElem_ofFn,List.getElem_map,Function.comp_apply,Packet.height,
      List.get_eq_getElem]

private theorem restore (p : Packet) (es : Edges (Fin p.width)) :
    (es.map (rename Fin.val)).map (rename p.coord) = es := by
  rw [List.map_map]
  have same (i : Fin p.width) : p.coord i.val = i := by
    rw [Packet.coord,dif_pos i.isLt]
  suffices (rename p.coord ∘ rename Fin.val) = id from by rw [this,List.map_id]
  funext e
  simp [rename,same]

private theorem erase (p : Packet) (es : Edges Nat)
    (ok : ∀ e ∈ es, e.1 < p.width ∧ e.2 < p.width) :
    es = (es.map (rename p.coord)).map (rename Fin.val) := by
  rw [List.map_map]
  conv => lhs; rw [←List.map_id (l := es)]
  apply List.map_congr_left
  intro e m
  obtain ⟨a,b⟩ := ok e m
  simp only [Function.comp_apply,rename,Packet.coord,dif_pos a,dif_pos b,id_eq]

theorem correct (p : Packet) (ok : p.Valid) : (encode A p).Yes rank ↔ p.Yes A := by
  constructor
  · rintro ⟨n,d,c,v,ed,ec,ev,yes⟩
    rw [words] at ev
    have len := congrArg List.length ev
    simp only [List.length_ofFn] at len
    subst n
    have hd : p.pre = d := by
      rw [Packet.pre,show p.d = _ from ed,restore]
    have hc : p.post = c := by
      rw [Packet.post,show p.c = _ from ec,restore]
    have hv : A.spine ∘ p.height = v := by
      funext x
      apply injective
      have same := congrArg (fun l => l[x.val]?) ev
      simp only [List.getElem?_ofFn,dif_pos x.isLt,Option.some.injEq] at same
      exact same
    subst d c v
    exact yes
  · intro yes
    exact ⟨p.width,p.pre,p.post,A.spine ∘ p.height,
      erase p _ (fun e h => ok e (List.mem_append_left _ h)),
      erase p _ (fun e h => ok e (List.mem_append_right _ h)),words A p,yes⟩

def Document.cells (d : Document S) :=
  d.words.length + 3*(d.d.length+d.c.length) + 1 + (d.words.map List.length).sum

private theorem weight (xs : List Nat) :
    ((xs.map (preorder ∘ A.spine)).map List.length).sum =
      xs.length + xs.sum*rank A.g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,length,ih,
      List.length_cons,Nat.add_mul]
    omega

theorem cells_eq (p : Packet) : (encode A p).cells = Packet.written A p := by
  simp only [Document.cells,encode,List.length_map,weight,Packet.exact_written,
    Packet.cells,Packet.width]
  omega

end JCA.PureRun.Flat
