import NextXVI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {s t D n m k d g w u x N M : Nat}
variable {G : Game n} {C : Tour n m G.blue} {A P V H : Nat → Prop} {p q : List Nat}


/-- Separate finite obligations. They are arguments, not axioms. -/
def SixTests : Prop := RingTest 17 17 6 ∧ RingTest 18 19 7

theorem solveSix (proved : SixTests) (W : Window n m 6 d D g w u)
    (order : 2*6+d≤m+1) (pos : 1≤N) (le : N+u≤g) (width : 3≤w)
    (pair : PairedRing (G:=G) C) (top : ∀y,C.Out y → Covered D (Mask G C y))
    (hx : C.Out x) (peak : Picks D (Mask G C x))
    (o : Prepared G C A P V (ExceptionalBase G C x) H p q 6 D N w M u)
    (no : ¬ Has n (m+1) G.blue) : Has n (2*6+d) G.red := by
  have := W.board
  have := W.length
  have := W.shift
  have := W.split
  have := W.offset
  have := W.unit
  by_cases odd : u=1
  · have wn : w=3 := by omega
    have ge : g=2 := by omega
    have nn : N=1 := by omega
    subst odd wn ge nn
    exact sixShort W hx peak o no
  rcases (by omega : (d=5 ∧ D=6 ∧ m=16 ∧ n=22) ∨ (d=6 ∧ D=7 ∧ m=18 ∧ n=24)) with
    ⟨de,dd,me,ne⟩|⟨de,dd,me,ne⟩
  · subst de dd me ne
    exact proved.1 G C pair no ⟨x,hx,peak⟩ top
  subst de dd me ne
  exact proved.2 G C pair no ⟨x,hx,peak⟩ top

theorem stepSix (proved : SixTests) (hs : 16≤s) (ht : s≤t) (sm : s≤18)
    (f : Five s t) (known : Earlier (s+t)) : Exact s t (answer s t) := by
  rw [show answer s t=target s t by unfold answer;split <;> omega]
  apply exact_of_upper (by omega) ht
  intro J
  apply Classical.byContradiction
  intro avoid
  have nr : ¬Has (target s t) s J.red := fun e => avoid (.inl e)
  have nb : ¬Has (target s t) t J.blue := fun e => avoid (.inr e)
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
  have eqk : k=6 := by omega
  subst eqk
  exact badred (solveSix proved W order pos le width pair top hx p o no)

theorem throughEighteen (proved : SixTests) (hs : 3≤s) (ht : s≤t) (sm : s≤18) :
    Exact s t (answer s t) := by
  suffices all : ∀m,m≤38 → Earlier m by
    by_cases f : Five s t
    · have range : s+t≤38 := by unfold Five Critical.Tie at f;omega
      by_cases small : s≤16
      · exact throughSixteen hs ht small
      exact stepSix proved (by omega) ht sm f (all (s+t) range)
    exact except_five hs ht f
  intro m
  induction m with
  | zero => intro _ a b _ _ h;omega
  | succ m ih =>
    intro bound a b ha hb h
    by_cases small : a≤16
    · exact throughSixteen ha hb small
    by_cases f : Five a b
    · exact stepSix proved (by omega) hb (by omega) f (by have old := ih (by omega); intro x y hx hy xy; exact old x y hx hy (by omega))
    exact except_five ha hb f

theorem sixEquivalence : SixTests ↔
    (∀s t,3≤s → s≤t → s≤18 → Exact s t (answer s t)) := by
  constructor
  · exact fun h _ _ hs ht sm => throughEighteen h hs ht sm
  intro f
  constructor
  · exact diagonal17.mp (f 17 17 (by decide) (by decide) (by decide))
  intro J C _ no _ _
  have ok : Exact 18 19 24 := f 18 19 (by decide) (by decide) (by decide)
  exact (ok.1 J).resolve_right no

def FromSeven : Prop :=
  ∀ n m k d D g w u N M, Window n m k d D g w u →
    7≤k → 2*k+d≤m+1 → 1≤N → N+u≤g → 3≤w → k≤2*w+1 →
    D≤2*w+M+(if N+u=g then 0 else 1) →
    ∀ G : Game n, ∀ C : Tour n m G.blue, PairedRing (G:=G) C →
    (∀ y,C.Out y → Covered D (Mask G C y)) →
    ∀ x,C.Out x → Picks D (Mask G C x) →
    ∀ A P V H p q,Prepared G C A P V (ExceptionalBase G C x) H p q k D N w M u →
    ¬Has n (m+1) G.blue → Has n (2*k+d) G.red

theorem sufficient19 (proved : SixTests) (solve : FromSeven) : FullFormula := by
  apply sufficient16
  intro n m k d D g w u N M W big order pos le width gap last G C pair top x hx p A P V H l q o no
  by_cases ex : k=6
  · subst ex
    exact solveSix proved W order pos le width pair top hx p o no
  exact solve n m k d D g w u N M W (by omega) order pos le width gap last G C
    pair top x hx p A P V H l q o no

#check throughEighteen
#check sixEquivalence
#check sufficient19
#print axioms Finish.sixEquivalence
#print axioms Finish.sufficient19
end WildCycles.Finish
