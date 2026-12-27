import FirstOpenXIII
import FinishedRangeXII
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def HeightOK (s t D : Nat) :=
  5*D + (if 4≤t-1-2*D then 1 else 0) + (if 5≤t-1-2*D then 1 else 0) ≤
    t-1 + 2*(s-thirds s) ∧ (s=15 → t=16 → D≤6)

def FinalWindow : Prop :=
  ∀s t D, 15≤s → s≤t → Five s t → doubles s t<D → t-1≤2*D+doubles s t →
    HeightOK s t D → ¬Excluded s t D →
    ∀J : Game (target s t), Obstruction s t J → Peak (s:=s) (t:=t) J D →
    (∀c : Tour (target s t) (t-1) J.blue, PairedRing (G:=J) c →
       ∀x, c.Out x → Picks D (Mask J c x) →
       ∀l, Count l (ExceptionalBase J c x) → Needs (bases s t) (doubles s t) D (slack s t) l) →
    False

theorem last_window : FullFormula ↔ FinalWindow := by
  constructor
  · intro full s t D hs ht _ _ _ _ _ J bad _ _
    have up := (full s t (by omega) ht).1
    rw [show answer s t=target s t by unfold answer;split <;> omega] at up
    exact bad.nr ((up J).resolve_right bad.nb)
  intro work
  apply peaks_only.mpr
  intro s t D hs ht near old bound trim excl J bad peak other
  have five := five_needed hs ht near old bound trim J bad peak
  by_cases sm : s≤14
  · have up := (all_fourteen (by omega) ht sm).1
    rw [show answer s t=target s t by unfold answer;split <;> omega] at up
    exact bad.nr ((up J).resolve_right bad.nb)
  obtain ⟨C,H,x,hx,p⟩ := peak.att
  have up := final_height (by omega : 15≤s) ht five J bad.nr bad.nb C H hx p (peak.top C H)
  exact work s t D (by omega) ht five (by unfold Above at old;omega) trim up excl J bad peak other

theorem counting_limit (hh : 6≤h) :
    Five (3*h) (3*h+1) ∧ h<h+1 ∧ 3*h≤2*(h+1)+h ∧ HeightOK (3*h) (3*h+1) (h+1) ∧
    ¬Excluded (3*h) (3*h+1) (h+1) ∧ Needs h h (h+1) 0 0 ∧
    ¬Paths h 1 (h+1) (h-2) 0 0 := by
  refine ⟨by unfold Five Tie;omega,by omega,by omega,?_,?_,?_,?_⟩
  · unfold HeightOK thirds
    split <;> split <;> omega
  · unfold Excluded;omega
  · unfold Needs;omega
  · unfold Paths CanBuild CanProtect; rintro (⟨p,t,y,_,_,_,_,_,_⟩|_)
    · omega
    · omega

#check last_window
#check counting_limit
#print axioms Track.last_window
#print axioms Track.counting_limit
end WildCycles.Track
