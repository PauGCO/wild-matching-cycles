import FiveOutXIV
import LastBoundXIII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Spread (s t : Nat) (J : Game (target s t)) : Prop :=
  ∀ C : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) C →
  ∀x D, C.Out x → Count D (Mask J C x) → s-2*thirds s<D →
      Outlet J C x ∧ Picks (D+1) (UnionMask J C)

theorem spread_of_bad (hs : 15≤s) (ht : s≤t) (f : Five s t)
    (J : Game (target s t)) (nr : ¬ Has (target s t) s J.red)
    (nb : ¬ Has (target s t) t J.blue) : Spread s t J := by
  intro C H x D hx p high
  have y := five_outlet hs ht f J nr nb C H hx p.1 p.2 high
  exact ⟨y,union_extra hx p.1 y⟩

def SpreadWindow : Prop :=
  ∀s t D, 15≤s → s≤t → Five s t → doubles s t<D → t-1≤2*D+doubles s t →
    HeightOK s t D → ¬Excluded s t D →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D → Spread s t J →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False

theorem spread_window : FullFormula ↔ SpreadWindow := by
  rw [last_window]
  constructor
  · intro h s t D hs ht f low high cap ex J bad peak _ other
    exact h s t D hs ht f low high cap ex J bad peak other
  intro h s t D hs ht f low high cap ex J bad peak other
  exact h s t D hs ht f low high cap ex J bad peak
    (spread_of_bad hs ht f J bad.nr bad.nb) other

def SixSpread : Prop :=
  ∀ J : Game 20, ¬Has 20 16 J.blue → Spread 15 16 J →
    ∀ C : Tour 20 15 J.blue, (∀y,C.Out y → Covered 6 (Mask J C y)) →
      (∃x,C.Out x ∧ Picks 6 (Mask J C x)) → Picks 7 (UnionMask J C) → Has 20 15 J.red

theorem six_spread : Exact 15 16 20 ↔ SixSpread := by
  rw [first_open]
  constructor
  · intro test J nb _ C cap pick _
    refine test J C ?_ nb pick cap
    intro i hi;have sz := C.bound _ hi
    change mate (C.v i)<20;unfold mate;split <;> omega
  intro test J C _ nb ⟨x,hx,p⟩ cap
  apply Classical.byContradiction;intro nr
  have h := spread_of_bad (by decide : 15≤15) (by decide : 15≤16)
      (by unfold Five Tie;omega) J nr nb
  exact nr (test J nb h C cap ⟨x,hx,p⟩ (fifteen_out J nr nb C hx p).2)

#check spread_window
#check six_spread
#print axioms Track.spread_window
#print axioms Track.six_spread
end WildCycles.Track
