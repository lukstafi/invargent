import JCA.Repeated.Context

namespace JCA.Repeated.Context
open Branching Binary History Pattern Size

variable {A X V Y S : Type} [DecidableEq A] {r : S → Nat}
    (ls : Cover A) (rs : Table A) (P : Padding r)

theorem closed (t : T A) :
    enc ls rs (literal t) = constTree (code (catalog ls rs) (literal t)) := by
  let L := catalog ls rs
  have unpack (x y : T A) :
      code L (literal (.pair x y)) = suffix L 0 (.inl none)
        [code L (literal x),code L (literal y)] := by
    rw [code,literal,binary,encode,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    rfl
  change _ = constTree (code L _)
  induction t with
  | atom a =>
    rw [enc,code,literal,literal,encode,encode,constTree,suffix_sub]
    rfl
  | pair a b ih jh =>
    rw [literal,enc_pair,unpack,ih,jh]
    simp only [constTree,suffix_sub,List.map_cons,List.map_nil]
    rfl

def padded : Raw → Tree r
  | .a | .b => (kit P).atom
  | .fork l t => (kit P).fork (padded l) (padded t)
  | .hole x => nomatch x

theorem ground (σ : X → V) (t : Raw) :
    write P σ (constTree t) = lift (padded P t) := by
  induction t with
  | hole x => exact x.elim
  | a => exact write_leaf P σ
  | b => exact write_leaf P σ
  | fork l t ih jh =>
    change write P σ (.fork (constTree l) (constTree t)) = _
    rw [write_fork,ih,jh,padded,Colouring.Kit.fork,Colouring.Kit.pair,lift]
    congr 1
    funext i
    split
    · rfl
    · split <;> rfl

def block (t : T A) := padded P (code (catalog ls rs) (literal t))

theorem lifted (σ : Option (Fin 6) → V) (t : T A) :
    write P σ (enc ls rs (literal t)) = lift (block ls rs P t) := by
  rw [closed,ground,block]

variable {B U : Type} [DecidableEq B] [DecidableEq U]

theorem location (ls : Cover (Label A B U)) (rs : Table (Label A B U))
    (input : X → T B) (σ : Option (Fin 6) → V) :
    Context (kit P).pair (fun x => lift (block ls rs P ((input x).map Label.out)))
      (fun x => write P σ (Rules.goalExpr (L := catalog ls rs) (Diagram.first (input x)))) := by
  have path := map (packed ls rs input) (write P σ) (kit P).pair (write_fork P σ)
  simpa only [lifted] using path

end JCA.Repeated.Context
