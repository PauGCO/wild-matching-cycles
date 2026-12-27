import IndirectXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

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

theorem fifteenRing : RingTest 15 16 6 := by
  intro G C pair no ⟨x,hx,peak⟩ top
  have W : Window (target 15 16) (16-1) 5 5 6 1 3 0 := by constructor <;> decide
  apply Classical.byContradiction
  intro bad
  obtain ⟨N,qc⟩ := numberQ W C x
  have rem := remainder W pair top hx peak no bad qc
  have eq : N=1 := by omega
  subst N
  obtain ⟨A,P,V,H,p,q,M,o⟩ := prepareQ W pair top hx peak no qc (by decide)
  have := o.pairs
  rcases (by omega : M=0 ∨ M=1) with rfl|rfl
  · exact bad o.indirect15
  exact bad (o.direct15 (fun _ => bigPair o hx peak no (by decide)))

theorem exact1516 : Exact 15 16 20 := first_open.mpr fifteenRing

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

theorem reduceFormula (p : PositiveWindow) : FullFormula := sufficient (reduceLocal.mpr p)

#check exact1516
#check reduceFormula
#print axioms Finish.remainder
#print axioms Finish.fifteenRing
#print axioms Finish.exact1516
#print axioms Finish.reduceLocal
#print axioms Finish.reduceFormula
end WildCycles.Finish
