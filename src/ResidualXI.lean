import NearXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def Needs (k d D u l : Nat) : Prop :=
  let g := D-d
  D<5 ∨ D≤d ∨ D+1<k ∨ (2≤g ∧ D<k) ∨ (g=1 ∧ u=0) ∨
    l<2 ∨ D≤l ∨ (l+g≤k ∧ (l+u<g+2 ∨ (l+u=g+2 ∧ g+u≤2)))

def ThinPeaks : Prop :=
  ∀s t D, 13≤s → s≤t → t<startThree s →
    (Last s t D ∨ Border s t D ∨ doubles s t+2≤D) →
    D<doubles s t+bases s t →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False

theorem residual : FullFormula ↔ TwentyFive ∧ ThinPeaks := by
  constructor
  · intro full
    refine ⟨(reduced.mp full).1,?_⟩
    intro s t D hs ht _ _ _ J bad _ _
    have ok := (full s t (by omega) ht).1
    rw [show answer s t=target s t by unfold answer;split <;> omega] at ok
    exact bad.nr ((ok J).resolve_right bad.nb)
  rintro ⟨tests,thin⟩
  apply critical_split.mpr
  refine ⟨finite_exact.mp (new_finite.mp (final_finite.mp (finite25.mp tests))),?_⟩
  intro s t hs ht near
  refine ⟨false,?_⟩
  intro J bad _
  obtain ⟨D,peak⟩ := get_peak bad
  obtain ⟨c,H,x,hx,att⟩ := peak.att
  by_cases late : startThree s≤t
  · exact bad.nr (three_ring hs late J c H bad.nb ⟨x,hx,att⟩ (peak.top c H))
  have rest : Last s t D ∨ Border s t D ∨ doubles s t+2≤D := by
    rcases partition hs ht peak with m|g|b|a
    · exact False.elim (small_done s t D hs ht near m J bad peak)
    · exact .inr (.inr g)
    · exact .inr (.inl b)
    exact .inl a
  obtain ⟨size,_,_,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have large : 5≤bases s t ∧ 3≤doubles s t := by
    unfold doubles bases target thirds;split <;> omega
  have no : ¬ Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  have cap := count_le att (half_bound (q:=bases s t) (by omega : 10≤s) H
    (by omega) no bad.nr x hx)
  have lim : D<doubles s t+bases s t := by omega
  refine thin s t D hs ht (by omega) rest lim J bad peak ?_
  intro c H x hx p l q
  apply Classical.byContradiction;intro short
  unfold Needs at short;dsimp only at short
  have half := peak.range.2.2.1
  have red := near_ring (U:=slack s t) (r:=D-doubles s t) (k:=bases s t)
    H hx no p (peak.top c H) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by unfold slack;omega) (by omega) q (by omega) (by omega) (by omega) size half
  exact bad.nr (by rwa [show D+(2*bases s t-(D-doubles s t))=s by omega] at red)

#check residual
#print axioms Track.residual
end WildCycles.Track
