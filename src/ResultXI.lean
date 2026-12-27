import LinearXI
import BandXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

def Narrow (s t D : Nat) :=
  let d := doubles s t
  ((D=d+2 ∧ slack s t≤4) ∨ (d+3≤D ∧ slack s t≤D-d ∧ slack s t≤5)) ∧ D<d+bases s t

def LargeLeft : Prop := Required Narrow

theorem shrink (hs : 13≤s) (ht : s≤t) (dg : doubles s t+2≤D)
    (openCase : ¬Narrow s t D) : Closed s t D := by
  intro J bad peak
  have cap := peak.range.2.1
  have half := peak.range.2.2.1
  have less : D≤doubles s t+bases s t := by
    unfold doubles bases target thirds
    unfold highCap thirds at cap
    split <;> omega
  have q : 3≤doubles s t ∧ (bases s t≤doubles s t+2 ∨ slack s t=2) ∧
      bases s t≤doubles s t+3 := by
    unfold slack doubles bases target thirds
    split <;> omega
  obtain ⟨sz,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  by_cases zone : 6≤slack s t
  · have go : startAt s≤t := by
      unfold startAt;unfold slack doubles bases target thirds at zone;unfold thirds;split at zone <;> omega
    obtain ⟨c,H,x,hx,p⟩ := peak.att
    exact bad.nr (band_ring hs go J c H bad.nb ⟨x,hx,p⟩ (peak.top c H))
  have ok : Numeric (t-1) (bases s t) (doubles s t) D := by
    unfold Narrow at openCase
    dsimp only at openCase
    unfold slack at openCase q zone
    apply Or.inr;apply Or.inr
    omega
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  exact bad.nr (numeric_ok (by omega) ht ok J c H bad.nb ⟨x,hx,p⟩ (peak.top c H))

theorem large_iff : LargeCase ↔ LargeLeft := by
  constructor
  · intro h s t D hs ht near test
    apply h s t D hs ht near;unfold Narrow at test;dsimp only at test;omega
  intro h s t D hs ht near dg
  by_cases test : Narrow s t D
  · exact h s t D hs ht near test
  exact shrink hs ht dg test

theorem odd_part (lg : LargeLeft) (reg : RegularBorder) : StrongOdd :=
  odd_of_cases small_done (large_iff.mpr lg) reg

theorem five_part (lg : LargeLeft) (sh : ShortBorder) (last : FinalCase) : FiveAfter14 :=
  five_of_cases small_done (large_iff.mpr lg) sh last

theorem paper_iff :
    FullFormula ↔ FiniteLeft ∧ LargeLeft ∧ RegularBorder ∧ ShortBorder ∧ FinalCase := by
  rw [coverage,finite_equiv,large_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,small_done,h.2⟩⟩

theorem verified_now (hs : 3≤s) (ht : s≤t)
    (zone : s≤9 ∨ boundIX s≤t ∨ (10≤s ∧ bound s≤t) ∨ (11≤s ∧ line s≤t)) :
    Exact s t (answer s t) := by
  rcases zone with small|old|mid|long
  · exact verified_final hs ht (.inl small)
  · exact verified_final hs ht (.inr old)
  · have st : s<t := by unfold bound thirds at mid;omega
    rw [show answer s t=t+thirds s-1 by unfold answer target;split <;> (try split) <;> omega]
    exact row mid.1 mid.2
  have st : s<t := by unfold line thirds at long;omega
  rw [show answer s t=t+thirds s-1 by unfold answer target;split <;> (try split) <;> omega]
  exact linear_row long.1 long.2

#check paper_iff
#check verified_now
#print axioms Track.shrink
#print axioms Track.odd_part
#print axioms Track.five_part
#print axioms Track.paper_iff
#print axioms Track.verified_now
end WildCycles.Track
