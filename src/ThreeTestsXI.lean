import ShortPeakXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem offset11 : RingTest 11 12 4 := by
  intro J c H no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have stop : ¬Has (target 11 12) (12-1+1) J.blue := no
  have cap : ∀U : Tour (target 11 12) (12-1) J.blue,
      PairedRing (G:=J) U → ∀u,U.Out u → Covered 4 (Mask J U u) := by
    intro C h u hu
    apply (pick_or_cover 4 _).resolve_left;intro four
    have cov : ∀v,C.Out v → Covered (12-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i t => ⟨i,t.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le four (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    have half := half_ring C ha (fun ⟨c,_⟩ => stop ⟨c⟩) att
    have test : RingTest 11 12 j := by
      have := show j=5 by omega
      subst j;exact edge_test (by decide) (by decide) (by decide)
    exact nr (test J C h no ⟨a,ha,att⟩ ub)
  exact nr (smaller_peak H hx stop (by decide) (by decide) (by decide) p cap)

def last3 := last4.filter (fun z => !(z==(11,12,4)))
def ThreeLeft : Prop := ∀z ∈ last3,RingTest z.1 z.2.1 z.2.2
theorem count3 : last3.length=3 ∧ last3.Nodup := by decide
theorem table3 : last3 = [(11,11,4),(12,13,5),(12,14,5)] := by decide

theorem finite3 : ThreeLeft ↔ FourLeft := by
  constructor
  · intro test z hz
    by_cases h : z=(11,12,4)
    · rw [h];exact offset11
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

def Excluded (s t D : Nat) : Prop :=
  bases s t=D ∧ 4≤D ∧ t-1=3*D-1 ∧ s=3*D-1

theorem cannot_peak (hs : 13≤s) (ht : s≤t)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D) :
    ¬Excluded s t D := by
  rintro ⟨eq,large,length,e⟩
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  have no : ¬Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have res := smaller_peak H hx no (by omega) length large p peak.top
  rw [←e] at res;exact bad.nr res

def NarrowLeft : Prop :=
  ∀s t D, 13≤s → s≤t → t<startThree s →
    Above (bases s t) (doubles s t) D (slack s t) →
    D<doubles s t+bases s t → t-1≤2*D+doubles s t → ¬Excluded s t D →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False

theorem three_strip : FullFormula ↔ ThreeLeft ∧ ThreeStrip := by rw [finite3,four_strip]
theorem three_peaks : FullFormula ↔ ThreeLeft ∧ NarrowLeft := by
  rw [finite3,four_peaks]
  constructor
  · rintro ⟨fin,all⟩
    refine ⟨fin,?_⟩
    intro s t D hs ht near order bound trim _
    exact all s t D hs ht near order bound trim
  rintro ⟨fin,all⟩
  refine ⟨fin,?_⟩
  intro s t D hs ht near order bound trim J bad peak need
  exact all s t D hs ht near order bound trim (cannot_peak hs ht J bad peak) J bad peak need

theorem three_alternative (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ ThreeLeft ∧ Tests13 ∧ RestrictedFive := by rw [finite3,four_alternative d w]

#check three_strip
#check three_peaks
#check three_alternative
#print axioms Track.offset11
#print axioms Track.count3
#print axioms Track.table3
#print axioms Track.finite3
#print axioms Track.cannot_peak
#print axioms Track.three_strip
#print axioms Track.three_peaks
#print axioms Track.three_alternative
end WildCycles.Track
