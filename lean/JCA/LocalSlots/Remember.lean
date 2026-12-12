import JCA.LocalSlots.Fixed

namespace JCA.LocalSlots
open Programs

variable {S X : Type} {r : S → Nat} {k p d : Nat}

namespace Cache

def empty (k p d : Nat) : Cache k p d := checked d []

variable (c : Cache k p d) (xs : Packet (Ranked.rank k p))

def insert : Cache k p d :=
  if h : Packet.check xs then
    ⟨xs :: c.table,fun w m => by
      rcases List.mem_cons.mp m with e|mem
      · exact e ▸ (Packet.check_iff xs).mp h
      · exact c.valid _ mem⟩
  else c

theorem stores (ok : Packet.Valid xs) : xs ∈ (c.insert xs).table := by
  rw [insert,dif_pos ((Packet.check_iff _).mpr ok)]
  exact .head _

variable (P : Program r X) (symbols : Roster S)
  [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]
  [DecidableEq S] {H : Type} [DecidableEq H]

/-- Submit a proposed scheme for one program. The cache verifies its
    portable certificate before making it available to other programs. -/
def remember (q : X → P.Term H) : Cache k p d :=
  if h : supported P symbols k p d then
    let A := key P symbols h
    c.insert (packet (A.rename P) (fun x => (A.up P).term (numbered P.xs q x)))
  else c

omit [DecidableEq H] in
theorem query_of_hit {h : supported P symbols k p d = true}
    (hit : (pick ((key P symbols h).rename P) c.table).isSome = true) :
    ∃ q, query c P symbols = .found q := by
  let A := key P symbols h
  have e : (A.solve P c.table).isSome = true := by
    rw [Ranked.Key.solve,Option.isSome_map,solve,Option.isSome_map]
    exact hit
  obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp e
  exact ⟨q,by rw [query,dif_pos h,eq]⟩

theorem remembers (inside : Inside P symbols k p d)
    {q : X → P.Term H} (ok : Restricted.Accept P q) :
    ∃ w, query (c.remember P symbols q) P symbols = .found w := by
  have h := (supported_iff P symbols).mpr inside
  let A := key P symbols h
  let t := fun x => (A.up P).term (numbered P.xs q x)
  have a : Restricted.Accept (A.rename P) t := A.lift_accept P (number_accept P ok)
  have v := Packet.valid _ (A.separate P inside.2.2.1) a
  apply query_of_hit _ _ _ (h := h)
  rw [remember,dif_pos h]
  refine (present _).mpr ⟨clear_of_accept _ a,_,c.stores _ v,?_⟩
  exact (applicable_iff ..).mpr (fun i => ⟨Nat.le_refl _,id⟩)

end Cache
end JCA.LocalSlots
