import TightLocalXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def NewTest (m k d D : Nat) :=
  (2≤D ∧ 2*D≤d+1) ∨ (D=d+1 ∧ k≤D ∧ m=2*D+k) ∨
    (2*D+d+2≤m ∧ D+k+d≤m ∧ (d<D ∨ 3*d+1≤m))

instance (m k d D : Nat) : Decidable (NewTest m k d D) := by unfold NewTest;infer_instance

theorem new_test (hs : 10≤s) (ht : s≤t)
    (test : NewTest (t-1) (bases s t) (doubles s t) D) :
    RingTest s t D := by
  intro J c H no ⟨x,hx,p⟩ top
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by rw [show t-1+1=t by omega];exact no
  have stop : Stuck J c := fun ⟨z,_⟩ => nb ⟨z⟩
  have high : 4≤bases s t ∧ 2≤doubles s t := by
    unfold doubles bases target thirds;split <;> omega
  apply Eq.mp (congrArg (fun z => Has (target s t) z J.red) order)
  by_cases small : D≤1
  · exact sparse_subset (q:=bases s t) c H size (by omega) hk (by omega) top (by omega) (by omega)
  by_cases low : 2*D≤doubles s t+1
  · exact low_four H hx nb p top size (by omega) low (by omega) le width (by omega)
  rcases test with lo|⟨eq,lim,scale⟩|⟨wide,long,casework⟩
  · omega
  · have ans := first_two H hx nb p top lim (by omega) (by omega) (by omega) size (by omega)
    rwa [show D+(2*bases s t-1)=2*bases s t+doubles s t by omega] at ans
  by_cases big : doubles s t<D
  · exact tight_middle c H stop hx (by omega) hk (by omega) big p top wide long
  exact tight_free hx nb p top (by omega) hk wide long (by omega) (by omega) (by omega) (by omega)

theorem tied12 (later : ∀j,4≤j → j≤6 → RingTest 12 13 j) : RingTest 12 13 3 := by
  intro J c _ no ⟨x,hx,p⟩ top
  apply Classical.byContradiction;intro nr
  have n16 : target 12 13=16 := by decide
  have stop : ¬Has (target 12 13) (13-1+1) J.blue := no
  have cap : Cap J (13-1) 3 := by
    intro C u hu
    apply (pick_or_cover 3 _).resolve_left;intro four
    have H : PairedRing (G:=J) C := by
      intro i hi;have := C.bound _ hi;unfold mate;split <;> omega
    have cov : ∀v,C.Out v → Covered (13-1) (Mask J C v) :=
      fun _ _ => ⟨id,fun i h => ⟨i,h.1,rfl⟩⟩
    obtain ⟨j,_,ub,w⟩ := largest C cov
    have ge := count_le four (ub _ hu)
    obtain ⟨a,ha,att⟩ := w.resolve_left (by omega)
    have half := half_ring C ha (fun ⟨c,_⟩ => stop ⟨c⟩) att
    exact nr (later j (by omega) (by omega) J C H no ⟨a,ha,att⟩ ub)
  exact nr (tight_capped (k:=4) (d:=4) hx stop p top cap (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega))

def take18 (z : Nat × Nat × Nat) :=
  !(decide (NewTest (z.2.1-1) (bases z.1 z.2.1) (doubles z.1 z.2.1) z.2.2) ||
    z==(12,13,3))
def last18 := last25.filter take18
def Eighteen : Prop := ∀z ∈ last18, RingTest z.1 z.2.1 z.2.2

theorem count18 : last18.length=18 ∧ last18.Nodup := by decide

theorem finite18 : Eighteen ↔ TwentyFive := by
  constructor
  · intro test z hz
    obtain ⟨s,t,D⟩ := z
    by_cases keep : take18 (s,t,D)=true
    · exact test _ (List.mem_filter.mpr ⟨hz,keep⟩)
    by_cases special : (s,t,D)=(12,13,3)
    · have range : ∀j,4≤j → j≤6 → (12,13,j) ∈ last18 := by
        intro j h l;rcases (by omega : j=4 ∨ j=5 ∨ j=6) with rfl|rfl|rfl <;> decide
      rw [special];exact tied12 (fun j h l => test _ (range j h l))
    have range : last25.all (fun z => decide (10≤z.1 ∧ z.1≤z.2.1)) := by decide
    have shape := of_decide_eq_true (List.all_eq_true.mp range _ hz)
    exact new_test shape.1 shape.2 (by simpa [take18,special] using keep)
  intro test z hz
  exact test _ (List.mem_filter.mp hz).1

theorem reduced18 : FullFormula ↔ Eighteen ∧ ThreeStrip := by rw [finite18,reduced]

#check reduced18
#print axioms Track.new_test
#print axioms Track.tied12
#print axioms Track.count18
#print axioms Track.finite18
#print axioms Track.reduced18
end WildCycles.Track
