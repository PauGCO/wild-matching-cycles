import DegreeIX
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Critical
open Split
variable {n s t k v x : Nat} {J : Game n} {P Q : Nat → Prop} {E : Adj}

/-- Partition after excluding at most one vertex. The pivot may be outside the board. -/
structure Cut (n : Nat) (E : Adj) (v : Nat) (P Q : Nat → Prop) : Prop where
  left : ∃a,P a
  right : ∃b,Q b
  bp : ∀i,P i → i<n
  bq : ∀i,Q i → i<n
  sep : Sep P Q
  all : ∀i,i<n → i≠v → P i ∨ Q i
  miss : ∀i j,P i → Q j → ¬E i j

def TwoConnected (n : Nat) (E : Adj) : Prop :=
  3≤n ∧ ¬∃v P Q,Cut n E v P Q

theorem side_stock (cut : Cut n E v P Q) (degree : MinDegree n (k+1) E) :
    Picks (k+1) P := by
  obtain ⟨x,hx⟩ := cut.left
  have supply := drop_set (p:=k) (degree x (cut.bp x hx)) (one_cover v) (by omega)
  have incl : ∀i,Neighbours n E x i ∧ ¬i=v → P i := by
    rintro i ⟨⟨hi,_,red⟩,ne⟩
    exact (cut.all i hi ne).resolve_right (fun g => cut.miss x i hx g red)
  have unit : Picks 1 (fun i => i=x) :=
    ⟨fun _ => x,fun _ _ => rfl,fun _ _ _ _ _ => by omega⟩
  exact picks_join supply unit (by rintro _ q rfl;exact q.1.2.1 rfl)
    incl (by rintro _ rfl;exact hx)

theorem cut_blue (cut : Cut n J.red v P Q) (degree : MinDegree n (t/2+1) J.red)
    (even : n%2=0) (ht : 4≤t) : Has n t J.blue := by
  have left := side_stock cut degree
  have flip : Cut n J.red v Q P :=
    ⟨cut.right,cut.left,cut.bq,cut.bp,cut.sep.flip,fun i hi ne => (cut.all _ hi ne).symm,
     fun i j a b r => cut.miss j i b a (J.rsymm _ _ r)⟩
  obtain ⟨g,mg,ig⟩ := side_stock flip degree
  have hg : Row Q (t/2) g := ⟨fun i h => mg i (by omega),fun i j a b => ig i j (by omega) (by omega)⟩
  have cross : ∀i j,P i → Q j → J.blue i j := fun i j a b =>
    (J.cover i j (cut.bp _ a) (cut.bq _ b) (cut.sep.ne a b)).resolve_left (cut.miss _ _ a b)
  by_cases par : t%2=0
  · obtain ⟨f,mf,fi⟩ := left
    have hf : Row P (t/2) f := ⟨fun i h => mf i (by omega),fun i j a b => fi i j (by omega) (by omega)⟩
    have cyc := even_ring (G:=J.swap) (by omega) hf hg cut.sep cut.bp cut.bq
      (fun i hi => ⟨cross _ _ (hf.mem i hi) (hg.mem i hi),
        J.bsymm _ _ (cross _ _ (hf.mem _ (step_lt hi)) (hg.mem i hi))⟩)
    rwa [show 2*(t/2)=t by omega] at cyc
  obtain ⟨x,hx,avoid⟩ := has_extra left (one_cover (mate v)) (by omega)
  have sx := cut.bp _ hx
  have sy : mate x<n := by unfold mate;split <;> omega
  have pair := J.pair sx sy (has_mate x)
  have hy : P (mate x) := (cut.all _ sy (fun h => avoid (by rw [←h,mate_back]))).resolve_right
    (fun q => cut.miss _ _ hx q pair.1)
  obtain ⟨f,hf,a,b⟩ := Bridge.ordering left (by omega) hx hy (has_mate _).2
  rw [show t/2+1-1=t/2 by omega] at b
  have cyc := odd_ring (G:=J.swap) (by omega) hf hg cut.sep cut.bp cut.bq
    (fun i hi => ⟨cross _ _ (hf.mem i (by omega)) (hg.mem i hi),
        J.bsymm _ _ (cross _ _ (hf.mem (i+1) (by omega)) (hg.mem i hi))⟩)
    (by rw [a,b];exact J.bsymm _ _ pair.2)
  rwa [show 2*(t/2)+1=t by omega] at cyc

/-- Two classical inputs, both propositions used as hypotheses.
Adj entries on the diagonal and outside [0,n) never count in MinDegree or Has. -/
def DiracStatement : Prop := ∀n d (E : Adj), (∀i j,E i j → E j i) →
    TwoConnected n E → 2≤d → MinDegree n d E → ∃u, min n (2*d) ≤ u ∧ Has n u E

def WeakStatement : Prop := ∀n d (E : Adj), (∀i j,E i j → E j i) →
    n+2≤3*d → MinDegree n d E → Has n 3 E →
    ∀u,Has n u E → ∀s, 3≤s → s≤u → Has n s E

theorem dense_of_classics (dirac : DiracStatement) (weak : WeakStatement) : DenseTheory := by
  intro s t hs ht easy G triangle degree
  have even : target s t%2=0 := by unfold Exceptional at easy;omega
  obtain ⟨threshold,len,order⟩ := enough hs ht
  by_cases bad : ∃v P Q,Cut (target s t) G.red v P Q
  · obtain ⟨v,P,Q,cut⟩ := bad
    exact .inr (cut_blue cut degree even (by omega))
  have conn : TwoConnected (target s t) G.red := ⟨by omega,bad⟩
  obtain ⟨u,lo,cycle⟩ := dirac _ _ _ G.rsymm conn (by omega) degree
  exact .inl (weak _ _ _ G.rsymm threshold degree triangle u cycle s (by omega) (by omega))

theorem main_reduction (dirac : DiracStatement) (weak : WeakStatement) :
    FullFormula ↔ Tests10to12 ∧ Boundary 13 :=
  boundary_split (dense_of_classics dirac weak)

theorem pair30 (G : Game (target 30 30)) (bad : Obstruction 30 30 G)
    (U : Tour (target 30 30) (30-1) G.blue) {D : Nat}
    (hx : U.Out x) (bound : Covered D (Mask G U x)) : 6≤D := by
  have h := local_floor bad (by decide) (by decide) U hx (.inl (by decide)) bound
  have bx : x<40 := hx.1
  have small : mate x<target 30 30 := by change mate x<40;unfold mate;split <;> omega
  rw [if_pos small] at h
  change 15+1+1≤D+11 at h
  omega
end WildCycles.Critical
