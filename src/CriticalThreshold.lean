import CriticalChoices
import PeakX
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {D : Nat} {G : Game (target s t)}

/-- In the two odd critical rows this is exactly the additional
cycle bound needed for the changed cycle. -/
def OnSingleton (G : Game (target s t)) (D : Nat) : Prop :=
  target s t%2=1 → ∀c : Tour (target s t) (t-1) G.blue,
    ¬PairedRing (G:=G) c → ∀x,c.Out x → ¬Picks (D+2) (Mask G c x)

theorem peak_cap (peak : Peak (s:=s) (t:=t) G D)
    (supp : OnSingleton (s:=s) (t:=t) G D) :
    Cap G (t-1) (D+target s t%2) := by
  intro c x hx
  by_cases paired : PairedRing (G:=G) c
  · exact (peak.top c paired x hx).weaken (by omega)
  have odd : target s t%2=1 := by
    apply Classical.byContradiction;intro no
    apply paired
    intro i hi
    have := c.bound i hi
    unfold mate;split <;> omega
  rw [odd]
  exact (pick_or_cover (D+1) _).resolve_left (supp odd c paired x hx)

theorem last_parameters (hs : 13≤s) (ht : s≤t) (last : Last s t D)
    (eq : D=doubles s t) :
    4≤D ∧ 2*D+(D+target s t%2)≤t-1 ∧
    (t-1=2*D+(D+target s t%2) → tau s t=0 ∧ slack s t≤1) := by
  obtain ⟨_,_,hd,form,h⟩ := standard_sizes (by omega) ht
  have k : 5≤bases s t := by unfold bases target thirds;split <;> omega
  have size := (standard_sizes (by omega : 7≤s) ht).1
  unfold Last tau slack at last
  unfold tau slack
  omega

theorem critical_threshold (hs : 13≤s) (ht : s≤t) (last : Last s t D)
    (eq : D=doubles s t) (bad : Obstruction s t G)
    (peak : Peak (s:=s) (t:=t) G D) (supp : OnSingleton (s:=s) (t:=t) G D)
    (c : Tour (target s t) (t-1) G.blue) (paired : PairedRing (G:=G) c)
    (hx : c.Out x) (many : Picks D (Mask G c x))
    (hy : ExceptionalBase G c x y) (hz : ExceptionalBase G c x z) :
    Compatible (Choice G c x y) (Choice G c x z) ∨
      (tau s t=0 ∧ slack s t≤1 ∧ ∃v,∀i u,
        Choice G c x y i u ∨ Choice G c x z i u → u=v) := by
  obtain ⟨big,room,where_pin⟩ := last_parameters hs ht last eq
  have no : ¬ Has (target s t) (t-1+1) G.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  rcases choice_or_pin hx no (peak_cap peak supp) many big (peak.top c paired) room hy hz
    with ok|⟨tie,v,pin,_⟩
  · exact .inl ok
  exact .inr ⟨(where_pin tie).1,(where_pin tie).2,v,pin⟩

#print OnSingleton
#check critical_threshold
#print axioms Degree.peak_cap
#print axioms Degree.last_parameters
#print axioms Degree.critical_threshold
end WildCycles.Degree
