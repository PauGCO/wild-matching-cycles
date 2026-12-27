import RemainingXVI
import FiveViaXVI
import FiveDirectXVI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {s t D n m k d g w u x N M : Nat}
variable {G : Game n} {C : Tour n m G.blue} {A P V H : Nat → Prop} {p q : List Nat}

/-- The five-ordinary-vertex case absorbs four extra positions. -/
theorem sixShort (W : Window n m 6 d D 2 3 1)
    (hx : C.Out x) (peak : Picks D (Mask G C x))
    (o : Prepared G C A P V (ExceptionalBase G C x) H p q 6 D 1 3 M 1)
    (no : ¬ Has n (m+1) G.blue) : Has n (2*6+d) G.red := by
  have := W.shift
  have := W.room
  have := W.split
  have := o.pairs
  by_cases big : 6+M≤D
  · rw [show 2*6+d=D+10 by omega]
    exact o.byTwo big
  have e : D=6 := by omega
  have l : M=1 := by omega
  have f : d=4 := by omega
  subst D M d
  exact o.direct16 (fun _ => bigPair16 o hx peak no (by omega))

theorem localBounds (hs : 16≤s) (ht : s≤t) (f : Five s t)
    (J : Game (target s t)) (bad : Obstruction s t J)
    (peak : Peak (s:=s) (t:=t) J D) :
    doubles s t<D ∧ t-1≤2*D+doubles s t ∧ ¬Excluded s t D := by
  have h : 13≤s := by omega
  have near : t<startThree s := by unfold Five Critical.Tie at f;unfold startThree thirds;omega
  have rest : Degree.Last s t D ∨ Degree.Border s t D ∨ doubles s t+2≤D := by
    rcases Degree.partition h ht peak with m|g|b|a
    · exact False.elim (small_closed h ht m.1 m.2 J bad peak)
    · exact .inr (.inr g)
    · exact .inr (.inl b)
    exact .inl a
  have low := above h ht J bad peak (final_bound h ht J bad peak (thinner h ht near J bad peak rest))
  exact ⟨by unfold Above at low;omega,below_trim h ht J bad peak low,cannot_peak h ht J bad peak⟩

/-- Least counterexample with s≥16, under the usual order on s+t. -/
theorem smallest (hs : 16≤s) (ht : s≤t) (f : Five s t) (known : Earlier (s+t)) (J : Game (target s t))
    (nr : ¬Has (target s t) s J.red) (nb : ¬Has (target s t) t J.blue)
    :
    18≤s ∨ (s=17 ∧ t=17) := by
  have bad := obstruction (by omega : 10≤s) ht known nr nb
  obtain ⟨D,peak⟩ := get_peak bad
  obtain ⟨lo,hi,ex⟩ := localBounds hs ht f J bad peak
  obtain ⟨C,pair,x,hx,p⟩ := peak.att
  have height := final_height (by omega : 15≤s) ht f J nr nb C pair hx p (peak.top C pair)
  obtain ⟨k,d,g,w,u,W,eq⟩ := parameters (by omega) ht f lo hi peak.range.2.2.1 ex
  have no : ¬Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact nb
  have badred : ¬Has (target s t) (2*k+d) J.red := by rw [←eq];exact nr
  have top := peak.top C pair
  obtain ⟨N,qc⟩ := numberQ W C x
  obtain ⟨pos,le⟩ := remainder W pair top hx p no badred qc
  obtain ⟨A,P,V,H,l,q,M,o⟩ := prepareQ W pair top hx p no qc pos
  have big : 6≤k := by have := W.offset;omega
  have order : 2*k+d≤t-1+1 := by omega
  have := W.length
  have := W.shift
  have := W.split
  have := W.offset
  have := W.unit
  have th : thirds s=k := by unfold thirds;omega
  have pw : 1≤w := by have := height.1;omega
  obtain ⟨width,gap,last⟩ := o.tight W no badred le pw order big
  by_cases yay : 18≤s ∨ (s=17 ∧ t=17)
  · exact yay
  have unit : u=1 := by unfold Five Critical.Tie at f;omega
  have eqk : k=6 := by omega
  have wn : w=3 := by omega
  have ge : g=2 := by omega
  have nn : N=1 := by omega
  subst eqk wn ge nn unit
  exact False.elim (badred (sixShort W hx p o no))

end WildCycles.Finish

