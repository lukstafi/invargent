import JCA.PureRun.Packet

namespace JCA.PureRun
open Partition (Instance names mem_names)
open PurePin (Edges Equal label Forces Placement terms sample criterion)
open PurePin.Blocks (Port h)
open LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S X Y Z : Type} {rank : S → Nat}

theorem equal_rename (es : Edges X) (f : X → Y) (v : Y → Z) :
    Equal (es.map (rename f)) v ↔ Equal es (v ∘ f) := by
  simp only [Equal,List.forall_mem_map,rename,Function.comp_apply]

theorem placement_rename (d c : Edges X) (f : X → Y) (g : Y → X) (undo : ∀ x, g (f x) = x)
    (u : X → Nat) (v : Y → Nat) (same : v ∘ f = u) :
    Placement (d.map (rename f)) (c.map (rename f)) v ↔ Placement d c u := by
  subst u
  have transfer (s : Y → Nat) :
      Forces (d.map (rename f)) (c.map (rename f)) (label v s) ↔
      Forces d c (label (v ∘ f) (s ∘ f)) := by
    unfold Forces
    simp only [equal_rename]
    rfl
  constructor
  · rintro ⟨s,a,b,k⟩
    exact ⟨s ∘ f,(equal_rename ..).mp a,(equal_rename ..).mp b,(transfer _).mp k⟩
  · rintro ⟨s,a,b,k⟩
    refine ⟨s ∘ g,?_⟩
    rw [equal_rename,equal_rename,transfer,show (s ∘ g) ∘ f = s from
      funext fun x => congrArg s (undo x)]
    exact ⟨a,b,k⟩

namespace Packet
variable (p : Packet)

def coord (i : Nat) : Fin p.width :=
  if h : i < p.width then ⟨i,h⟩ else ⟨0,Nat.zero_lt_succ _⟩

def pre := p.d.map (rename p.coord)
def post := p.c.map (rename p.coord)
def height : Fin p.width → Nat := p.labels.get

def D (rank : S → Nat) := terms rank p.pre
def C (rank : S → Nat) := terms rank p.post
def exampleAt (A : Kit rank) := sample A p.height

def Yes (A : Kit rank) := Plain (p.D rank) (p.C rank) [p.exampleAt A]

def Valid := ∀ e ∈ p.d ++ p.c, e.1 < p.width ∧ e.2 < p.width
end Packet

variable (R : Instance)

theorem valid : (packet R).Valid := by
  intro e he
  rw [d_eq,c_eq,←List.map_append] at he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  rw [width_eq]
  exact ⟨in_range R x.1,in_range R x.2⟩

def encode (x : Port R) : Fin (packet R).width := (packet R).coord (number R x)

def decode (i : Fin (packet R).width) := (order R)[i.val]?.getD Port.hub

theorem encode_val (x : Port R) : (encode R x).val = number R x := by
  rw [encode,Packet.coord,dif_pos (by rw [width_eq]; exact in_range R x)]

theorem decode_encode (x : Port R) : decode R (encode R x) = x := by
  rw [decode,encode_val,inverse]
  rfl

theorem height_encode (x : Port R) : (packet R).height (encode R x) = h R x := by
  have e : (packet R).labels[(encode R x).val]? = some (h R x) := by
    rw [encode_val,labels_eq,List.getElem?_map,inverse]
    rfl
  exact (List.getElem?_eq_some_iff.mp e).choose_spec

theorem pre_eq : (packet R).pre = (PurePin.Blocks.D R).map (rename (encode R)) := by
  rw [Packet.pre,d_eq,List.map_map]
  rfl

theorem post_eq : (packet R).post = (PurePin.Blocks.C R).map (rename (encode R)) := by
  rw [Packet.post,c_eq,List.map_map]
  rfl

theorem agrees (A : Kit rank) : (packet R).Yes A ↔ PurePin.Blocks.question R A := by
  change PurePin.Problem A (packet R).pre (packet R).post (packet R).height ↔ _
  rw [PurePin.Blocks.question,criterion A mem_names,criterion A (PurePin.Blocks.all R),
    pre_eq,post_eq]
  exact placement_rename _ _ _ (decode R) (decode_encode R) _ _ (funext (height_encode R))

theorem reduction (A : Kit rank) (promise : R.Three) :
    Plain ((packet R).D rank) ((packet R).C rank) [(packet R).exampleAt A] ↔ R.Triples :=
  (agrees R A).trans (PurePin.Blocks.reduction A promise)

end JCA.PureRun
