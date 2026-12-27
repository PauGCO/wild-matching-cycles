import FewerXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def DegreesLeft (k d D u : Nat) : Prop :=
  (D=d ∧ k-d+u≤1) ∨ (D=d+1 ∧ u≤1) ∨ (d+2≤D ∧ 2*(D-d)≤k+u)

theorem thinner (hs : 13≤s) (ht : s≤t) (near : t<startThree s)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D)
    (old : Last s t D ∨ Border s t D ∨ doubles s t+2≤D) :
    DegreesLeft (bases s t) (doubles s t) D (slack s t) := by
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have large : 5≤bases s t ∧ 3≤doubles s t := by
    unfold doubles bases target thirds;split <;> omega
  have half := peak.range.2.2.1
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  have no : ¬ Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have nr : ¬NewTest (t-1) (bases s t) (doubles s t) D := by
    intro test;exact bad.nr (new_test (by omega) ht test J c H bad.nb ⟨x,hx,p⟩ (peak.top c H))
  unfold Last Border tau at old
  unfold DegreesLeft
  by_cases equal : D+1=doubles s t
  · have eq : bases s t=doubles s t ∧ slack s t=0 := by omega
    unfold slack at eq
    have cap : Cap J (t-1) D := by
      intro C;apply peak.top
      intro i hi;have := C.bound _ hi
      unfold mate;split <;> omega
    exact False.elim (bad.nr (by
      have red := tight_capped (k:=bases s t) (d:=doubles s t) hx no p (peak.top c H)
        cap (by omega) (by omega) hk (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [order] at red))
  unfold NewTest at nr
  have u2 : slack s t≤2 := by
    unfold startThree thirds at near;unfold slack doubles bases target thirds;split <;> omega
  unfold slack at old u2 ⊢
  omega

def PeaksLeft : Prop :=
  ∀s t D, 13≤s → s≤t → t<startThree s →
    DegreesLeft (bases s t) (doubles s t) D (slack s t) →
    D<doubles s t+bases s t →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False

theorem peaks_reduction : FullFormula ↔ Eighteen ∧ PeaksLeft := by
  rw [finite18]
  constructor
  · intro full
    refine ⟨(reduced.mp full).1,?_⟩
    intro s t D hs ht _ _ _ J bad _ _
    have ok := (full s t (by omega) ht).1
    rw [show answer s t=target s t by unfold answer;split <;> omega] at ok
    exact bad.nr ((ok J).resolve_right bad.nb)
  rintro ⟨tests,thin⟩
  apply residual.mpr
  refine ⟨tests,?_⟩
  intro s t D hs ht near old bound J bad peak need
  exact thin s t D hs ht near (thinner hs ht near J bad peak old) bound J bad peak need

theorem remaining_five (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ Eighteen ∧ Tests13 ∧ RestrictedFive := by
  rw [finite18,five_route d w]

#check peaks_reduction
#check remaining_five
#print axioms Track.thinner
#print axioms Track.peaks_reduction
#print axioms Track.remaining_five
end WildCycles.Track
