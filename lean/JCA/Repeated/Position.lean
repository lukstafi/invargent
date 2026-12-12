import JCA.Repeated.Ground
import JCA.Repeated.One

namespace JCA.Repeated
open Branching Binary History Pattern Size Colouring

variable {S V X : Type} {r : S → Nat} (P : Padding r)

/-- A single position in a term. The fixed siblings can use any of
    the public variables. Above the position we use only padded forks. -/
inductive Position (r : S → Nat) (V : Type) where
  | root
  | left (pos : Position r V) (sibling : Pattern r V)
  | right (sibling : Pattern r V) (pos : Position r V)

namespace Position

def put : Position r V → Tree r → Pattern r V
  | .root,t => lift t
  | .left q u,t => (kit P).pair (put q t) u
  | .right u q,t => (kit P).pair u (put q t)

theorem fixed {ground : X → Tree r} {term : X → Pattern r V}
    (h : Context (kit P).pair (fun x => lift (ground x)) term) :
    ∃ q : Position r V, ∀ x, q.put P (ground x) = term x := by
  induction h with
  | hole => exact ⟨.root,fun _ => rfl⟩
  | left _ t ih =>
    obtain ⟨q,ok⟩ := ih
    exact ⟨.left q t,fun x => by rw [put,ok]⟩
  | right t _ ih =>
    obtain ⟨q,ok⟩ := ih
    exact ⟨.right t q,fun x => by rw [put,ok]⟩

theorem overhead (q : Position r V) : ∃ b : Nat, ∀ t, size (q.put P t) = b + t.nodes := by
  have branch := P.branch
  induction q with
  | root => exact ⟨0,fun t => by simp [put]⟩
  | left q u ih =>
    obtain ⟨b,ok⟩ := ih
    refine ⟨b + size u + r P.f - 1,?_⟩
    intro t
    have cost := (kit P).pair_size (q.put P t) u
    rw [ok] at cost
    rw [put]
    change _ + 1 = _ + r P.f at cost
    omega
  | right u q ih =>
    obtain ⟨b,ok⟩ := ih
    refine ⟨b + size u + r P.f - 1,?_⟩
    intro t
    have cost := (kit P).pair_size u (q.put P t)
    rw [ok] at cost
    rw [put]
    change _ + 1 = _ + r P.f at cost
    omega

end Position

namespace Indexed

variable {A B U : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U]
  (D : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U) (input : X → T B)

def ground (x : X) : Tree r :=
  Context.block (letters as bs us) (D.table as us) P ((input x).map Label.out)

theorem place :
    let F := build D as bs us P input
    ∃ q : Position r (Names 6 F.width), ∀ x,
      [Eqn.mk (hole (outputAt 6 F.width)) (q.put P (ground P D as bs us input x))] =
      F.family.conclusion x := by
  let F := build D as bs us P input
  obtain ⟨q,ok⟩ := Position.fixed P (Context.location P (letters as bs us) (D.table as us)
    input (resultAt F.width))
  exact ⟨q,fun x => by rw [ground,ok]; rfl⟩

end Indexed
end JCA.Repeated
