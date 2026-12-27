import LongPeakXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


def last8 := last9.filter (fun z => !(z==(11,11,3)))
def EightLeft : Prop := ∀z ∈ last8,RingTest z.1 z.2.1 z.2.2
theorem count8 : last8.length=8 ∧ last8.Nodup := by decide
theorem table8 : last8 = [(10,10,3),(11,11,4),(11,12,4),
    (12,12,4),(12,13,4),(12,13,5),(12,14,4),(12,14,5)] := by decide

theorem finite8 : EightLeft ↔ NineLeft := by
  constructor
  · intro test z hz
    by_cases h : z=(11,11,3)
    · rw [h];exact tied11 (test (11,11,4) (by decide))
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

def Frontier (k d D u : Nat) : Prop :=
  (D=d ∧ k=d ∧ u=0) ∨ (D=d+1 ∧ u≤1) ∨ (d+2≤D ∧ 2*(D-d)≤k+u)

theorem final_bound (hs : 13≤s) (ht : s≤t)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D)
    (old : DegreesLeft (bases s t) (doubles s t) D (slack s t)) :
    Frontier (bases s t) (doubles s t) D (slack s t) := by
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have large : 5≤bases s t ∧ 3≤doubles s t := by
    unfold doubles bases target thirds;split <;> omega
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  have no : ¬ Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  unfold DegreesLeft at old;unfold Frontier
  rcases old with ⟨eq,lim⟩|other
  · by_cases tight : bases s t=doubles s t ∧ slack s t=0
    · exact .inl ⟨eq,tight⟩
    unfold slack at tight lim
    have sol := walk_peak H hx no (by omega) p peak.top (by omega) size hk (by omega)
    rw [eq,order] at sol
    exact False.elim (bad.nr sol)
  exact .inr other

def Unresolved : Prop :=
  ∀s t D, 13≤s → s≤t → t<startThree s →
    Frontier (bases s t) (doubles s t) D (slack s t) →
    D<doubles s t+bases s t →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False


theorem final_strip : FullFormula ↔ EightLeft ∧ ThreeStrip := by rw [finite8,reduced9]
theorem final_peaks : FullFormula ↔ EightLeft ∧ Unresolved := by
  rw [finite8,peaks9]
  constructor
  · rintro ⟨fin,all⟩
    refine ⟨fin,?_⟩
    intro s t D hs ht near order bound
    apply all s t D hs ht near _ bound
    rcases order with ⟨h,tie,u⟩|other
    · exact .inl ⟨h,by omega⟩
    exact .inr other
  rintro ⟨fin,all⟩
  refine ⟨fin,?_⟩
  intro s t D hs ht near order bound J bad peak need
  exact all s t D hs ht near (final_bound hs ht J bad peak order) bound J bad peak need

theorem final_five (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ EightLeft ∧ Tests13 ∧ RestrictedFive := by rw [finite8,five9 d w]

#check final_strip
#check final_peaks
#check final_five
#print axioms Track.count8
#print axioms Track.table8
#print axioms Track.finite8
#print axioms Track.final_bound
#print axioms Track.final_strip
#print axioms Track.final_peaks
#print axioms Track.final_five
end WildCycles.Track
