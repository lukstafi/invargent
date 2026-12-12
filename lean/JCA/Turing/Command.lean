import JCA.Stacks.Machine

namespace JCA.Turing
open Stacks

/-- A test pops one letter when possible. It can branch on that
    letter or on an empty stack. A push has one fixed successor. -/
inductive Command (S A : Type)
  | test (side : Bool) (empty : S) (pop : A → S)
  | push (side : Bool) (a : A) (tgt : S)
  | stop

namespace Command
variable {S A : Type}

/-- One instruction for each state gives a deterministic stack program. -/
def exec : Command S A → List A → List A → Option (Config S A)
  | .test false q _, [], r => some ⟨q,[],r⟩
  | .test false _ pop, a::l, r => some ⟨pop a,l,r⟩
  | .test true q _, l, [] => some ⟨q,l,[]⟩
  | .test true _ pop, l, a::r => some ⟨pop a,l,r⟩
  | .push false a q, l, r => some ⟨q,a::l,r⟩
  | .push true a q, l, r => some ⟨q,l,a::r⟩
  | .stop, _, _ => none

def edges (alphabet : Binary.Cover A) (src : S) : Command S A → List (Edge S A)
  | .test side q pop =>
    ⟨src,q,side,.empty⟩ :: alphabet.items.map (fun a => ⟨src,pop a,side,.pop a⟩)
  | .push side a q => [⟨src,q,side,.push a⟩]
  | .stop => []

variable (alphabet : Binary.Cover A)

theorem edge_exec (src : S) (c : Command S A) {x y : Config S A}
    (h : Step (edges alphabet src c) x y) :
    x.state = src ∧ c.exec x.left x.right = some y := by
  obtain ⟨e,m,u,v,t,rfl,rfl,z⟩ := h
  cases c with
  | stop => simp [edges] at m
  | push side a tgt =>
    obtain rfl := List.mem_singleton.mp m
    change v = a::u at z
    subst v
    cases side <;> exact ⟨rfl,rfl⟩
  | test side empty pop =>
    rcases List.mem_cons.mp m with rfl | m
    · change u = [] ∧ v = [] at z
      obtain ⟨rfl,rfl⟩ := z
      cases side <;> exact ⟨rfl,rfl⟩
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
      change u = a::v at z
      subst u
      cases side <;> exact ⟨rfl,rfl⟩

theorem exec_edge (src : S) (c : Command S A) (l r : List A) (y : Config S A)
    (h : c.exec l r = some y) :
    Step (edges alphabet src c) ⟨src,l,r⟩ y := by
  cases c with
  | stop => cases h
  | push side a tgt =>
    cases side <;> cases h
    · exact ⟨_,.head _,l,a::l,r,rfl,rfl,rfl⟩
    · exact ⟨_,.head _,r,a::r,l,rfl,rfl,rfl⟩
  | test side empty pop =>
    have pop_edge (a : A) : (⟨src,pop a,side,.pop a⟩ : Edge S A) ∈
        edges alphabet src (.test side empty pop) :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,alphabet.complete _,rfl⟩)
    cases side
    · cases l with
      | nil => cases h; exact ⟨_,.head _,[],[],r,rfl,rfl,rfl,rfl⟩
      | cons a l => cases h; exact ⟨_,pop_edge a,a::l,l,r,rfl,rfl,rfl⟩
    · cases r with
      | nil => cases h; exact ⟨_,.head _,[],[],l,rfl,rfl,rfl,rfl⟩
      | cons a r => cases h; exact ⟨_,pop_edge a,a::r,r,l,rfl,rfl,rfl⟩

def program (qs : Binary.Cover S) (code : S → Command S A) :=
  qs.items.flatMap fun q => edges alphabet q (code q)

theorem program_step (qs : Binary.Cover S) (code : S → Command S A)
    (x y : Config S A) :
    Step (program alphabet qs code) x y ↔ (code x.state).exec x.left x.right = some y := by
  obtain ⟨q,l,r⟩ := x
  constructor
  · rintro ⟨e,m,h⟩
    obtain ⟨p,_,i⟩ := List.mem_flatMap.mp m
    obtain ⟨same,z⟩ := edge_exec alphabet p (code p) ⟨e,i,h⟩
    change q = p at same
    subst p
    exact z
  · intro z
    obtain ⟨e,m,h⟩ := exec_edge alphabet q (code q) l r y z
    exact ⟨e,List.mem_flatMap.mpr ⟨q,qs.complete _,m⟩,h⟩

end Command
end JCA.Turing
