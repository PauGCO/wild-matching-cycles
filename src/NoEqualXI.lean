import PerfectPeakXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem tied13 (later : RingTest 12 13 5) : RingTest 12 13 4 := by
  intro J c _ no ⟨x,hx,p⟩ _
  apply Classical.byContradiction;intro nr
  have stop : ¬Has (target 12 13) (13-1+1) J.blue := no
  have cap : Cap J (13-1) 4 := by
    intro C u hu
    apply (pick_or_cover 4 _).resolve_left;intro four
    have cov : ∀v,C.Out v → Covered (13-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i t => ⟨i,t.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le four (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    have half := half_ring C ha (fun ⟨c,_⟩ => stop ⟨c⟩) att
    have test : RingTest 12 13 j := by
      rcases (by omega : j=5 ∨ j=6) with rfl|rfl
      · exact later
      exact edge_test (by decide) (by decide) (by decide)
    have h : PairedRing (G:=J) C := by
      intro i hi;have sz := C.bound _ hi
      change C.v i<16 at sz;change mate (C.v i)<16
      unfold mate;split <;> omega
    exact nr (test J C h no ⟨a,ha,att⟩ ub)
  exact nr (perfect_peak hx stop (by decide) (by decide) p cap (by decide))

def last5 := last6.filter (fun z => !(z==(12,13,4)))
def FiveLeft : Prop := ∀z ∈ last5,RingTest z.1 z.2.1 z.2.2
theorem count5 : last5.length=5 ∧ last5.Nodup := by decide
theorem table5 : last5 = [(11,11,4),(11,12,4),(12,12,4),(12,13,5),(12,14,5)] := by decide

theorem finite5 : FiveLeft ↔ SixLeft := by
  constructor
  · intro test z hz
    by_cases h : z=(12,13,4)
    · rw [h];exact tied13 (test (12,13,5) (by decide))
    exact test z (List.mem_filter.mpr ⟨hz,by simp [h]⟩)
  intro test z hz
  exact test z (List.mem_filter.mp hz).1

def Above (k d D u : Nat) : Prop :=
  (D=d+1 ∧ u≤1) ∨ (d+2≤D ∧ 2*(D-d)≤k+u)

theorem above (hs : 13≤s) (ht : s≤t)
    (J : Game (target s t)) (bad : Obstruction s t J) (peak : Peak (s:=s) (t:=t) J D)
    (old : Frontier (bases s t) (doubles s t) D (slack s t)) :
    Above (bases s t) (doubles s t) D (slack s t) := by
  rcases old with ⟨eq,kd,zero⟩|later
  · exfalso
    obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
    obtain ⟨c,H,x,hx,p⟩ := peak.att
    have no : ¬Has (target s t) (t-1+1) J.blue := by
      rw [show t-1+1=t by omega];exact bad.nb
    unfold slack at zero
    have board : target s t=4*D := by omega
    have cap : Cap J (t-1) D := by
      intro C;apply peak.top
      intro i hi;have := C.bound _ hi;unfold mate;split <;> omega
    have res := perfect_peak hx no board (by omega) p cap (by omega)
    rw [show 3*D=s by omega] at res
    exact bad.nr res
  exact later

def AboveLeft : Prop :=
  ∀s t D, 13≤s → s≤t → t<startThree s →
    Above (bases s t) (doubles s t) D (slack s t) →
    D<doubles s t+bases s t →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False

theorem five_strip : FullFormula ↔ FiveLeft ∧ ThreeStrip := by rw [finite5,six_strip]
theorem five_peaks : FullFormula ↔ FiveLeft ∧ AboveLeft := by
  rw [finite5,six_peaks]
  constructor
  · rintro ⟨fin,all⟩
    refine ⟨fin,?_⟩
    intro s t D hs ht near order bound
    exact all s t D hs ht near (.inr order) bound
  rintro ⟨fin,all⟩
  refine ⟨fin,?_⟩
  intro s t D hs ht near order bound J bad peak need
  exact all s t D hs ht near (above hs ht J bad peak order) bound J bad peak need

theorem five_alternative (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ FiveLeft ∧ Tests13 ∧ RestrictedFive := by rw [finite5,six_five d w]

#check five_strip
#check five_peaks
#check five_alternative
#print axioms Track.tied13
#print axioms Track.count5
#print axioms Track.table5
#print axioms Track.finite5
#print axioms Track.above
#print axioms Track.five_strip
#print axioms Track.five_peaks
#print axioms Track.five_alternative
end WildCycles.Track
