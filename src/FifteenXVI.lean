import CaseIIXVI
import CaseIXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Degree Folds Track

theorem numberQ (W : Window n m k d D g w u) (C : Tour n m G.blue) (x : Nat) :
    ∃N,Count N (ExceptionalBase G C x) := by
  have cov : Covered k (ExceptionalBase G C x) :=
    restrict_cov (C.outside_cover (by rw [W.board];omega)) (fun _ z => z.1)
  obtain ⟨N,_,num⟩ := measure cov
  exact ⟨N,num⟩

theorem remainder (W : Window n m k d D g w u)
    (pair : PairedRing (G:=G) C) (top : ∀y,C.Out y → Covered D (Mask G C y))
    (hx : C.Out x) (peak : Picks D (Mask G C x)) (no : ¬ Has n (m+1) G.blue)
    (bad : ¬Has n (2*k+d) G.red) (qc : Count N (ExceptionalBase G C x)) :
    1≤N ∧ N+u≤g := by
  obtain ⟨y,hy⟩ := everyPeak W pair top no bad hx peak
  have lower := numBound (unitPick hy) qc.2 (fun _ h => h)
  exact ⟨lower,Nat.le_of_not_gt (fun e => bad (secondCase W pair top hx peak no qc e))⟩

/-- A residual statement which retains only the cases with an exceptional
outsider and a positive number of additional operations beyond w. -/
def PositiveWindow : Prop :=
  ∀ n m k d D g w u N, Window n m k d D g w u → 1≤N → N+u≤g →
  ∀ G : Game n, ∀ C : Tour n m G.blue, PairedRing (G:=G) C →
    (∀ y,C.Out y → Covered D (Mask G C y)) →
    ∀ x,C.Out x → Picks D (Mask G C x) → Count N (ExceptionalBase G C x) →
    ¬Has n (m+1) G.blue → Has n (2*k+d) G.red

theorem reduceLocal : LocalExtension ↔ PositiveWindow := by
  constructor
  · intro test n m k d D g w u N W _ _ G C pair top x hx peak _ no
    exact test _ _ _ _ _ _ _ _ W G C pair top ⟨_,hx,peak⟩ no
  intro test n m k d D g w u W G C pair top att no
  obtain ⟨x,hx,peak⟩ := att
  obtain ⟨N,qc⟩ := numberQ W C x
  apply Classical.byContradiction
  intro bad
  obtain ⟨pos,le⟩ := remainder W pair top hx peak no bad qc
  exact bad (test _ _ _ _ _ _ _ _ _ W pos le G C pair top x hx peak qc no)

end WildCycles.Finish
