import JCA.RationalTrees.Alphabet

namespace JCA.RationalTrees
open RationalReplay

variable {X Q : Type}

structure Trace (X : Type) where
  tail : Idx → T X
  mid : Idx → T X
  exit : Idx → T X
  stamp : Idx → T X

inductive Port where
  | tag (i j : Idx) (h : near i j)
  | clock (i j : Idx) (h : near i j)
  | payload (i j : Idx) (h : near i j)
  | grow (i j : Idx) (h : up i j)
  | cross (j : Idx) (h : bridge j)
  | stop (j : Idx)
  deriving DecidableEq

def swapIf {A : Type} (b : Bool) (p : A × A) : A × A :=
  if b then (p.2,p.1) else p

def localPair (m : Monitor X) (s : Trace X) : Port → T X × T X
  | .tag i j _ => (tag m false i,tag m true j)
  | .clock i j _ => (zero m false i,if up i j then tick (zero m true j) else zero m true j)
  | .payload i j _ => (leaf m false i,leaf m true j)
  | .grow i j _ => (leaf m false i,fork (leaf m true j) (leaf m true j))
  | .cross j _ => (atom,leaf m true j)
  | .stop j => (nil,cons (tag m true j) (s.stamp j) (s.exit j) nil)

def pair (m : Monitor X) (s : Trace X) (p : Port) := swapIf m.flip (localPair m s p)

def orient {A : Type} (b : Bool) (G : A → A → Prop) (x y : A) :=
  if b then G y x else G x y

def start (m : Monitor X) (s : Trace X) (i : Idx) :=
  cons (tag m false i) (zero m false i) (leaf m false i) (s.tail i)

/-- A trace uses the first observation for the initial lists and the
    second for the intermediate lists. The flag reverses the roles. -/
structure Check (G : T X → T X → Prop) (m : Monitor X) (x : T X) (s : Trace X) : Prop where
  forward : ∀ i j, up i j → orient m.flip G (start m s i) (s.mid j)
  backward : ∀ i j, down i j → orient m.flip G (s.tail i) (s.mid j)
  cross : ∀ j, bridge j → orient m.flip G x (s.exit j)

def SoundPorts (l r : Q → T X) (tr : Monitor X → Trace X) :=
  ∀ q, (HasAtom (l q) ∧ HasAtom (r q)) ∨ ∃ m p, (l q,r q) = pair m (tr m) p

def AllPorts (l r : Q → T X) (tr : Monitor X → Trace X) :=
  ∀ m p, ∃ q, (l q,r q) = pair m (tr m) p

def watch (v w : X → T X) (m : Monitor X) := if m.flip then w m.watch else v m.watch

def Witness (v w : X → T X) (tr : Monitor X → Trace X) :=
  ∀ {Q : Type} (l r : Q → T X), AllPorts l r tr →
    ∀ m, Check (GeneratedF l r) m (watch v w m) (tr m) ∧
      ∀ j, GeneratedF l r ((tr m).stamp j) ((tr m).stamp j) ∧
        GeneratedF l r ((tr m).exit j) ((tr m).exit j) ∧
        GeneratedF l r ((tr m).tail j) ((tr m).tail j) ∧
        GeneratedF l r ((tr m).mid j) ((tr m).mid j)

end JCA.RationalTrees
