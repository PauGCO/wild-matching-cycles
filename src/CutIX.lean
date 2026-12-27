import FiveIX
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Critical
open Split
variable {n s t k v x j d p : Nat} {J : Game n} {P Q : Nat → Prop} {E : Adj}

theorem cutoff_size (lo : Picks k P) (le : k≤p) :
    Picks p P ∨ ∃j, k≤j ∧ j<p ∧ Picks j P ∧ Covered j P := by
  induction p with
  | zero => rw [show k=0 by omega] at lo;exact .inl lo
  | succ p ih =>
    by_cases g : k=p+1
    · exact .inl (g ▸ lo)
    rcases ih (by omega) with yes|⟨j,l,r,a,b⟩
    · rcases pick_or_cover p P with enough|few
      · exact .inl enough
      exact .inr ⟨p,by omega,by omega,yes,few⟩
    exact .inr ⟨j,l,by omega,a,b⟩

theorem short_side (cut : Cut n J.red v P Q)
    (left : Picks k P) (lim : Covered k P)
    (hk : 2≤k) (sp : n+2≤3*k) (lt : k<t/2) (space : t+2≤n) :
    Has n t J.blue := by
  have full : Picks n (fun i => i<n) := ⟨id,fun _ h => h,fun _ _ _ _ e => e⟩
  have pool : Picks (n-k-1) Q := by
    have h := drop_set (p:=n-k-1) full (lim.add (one_cover v)) (by omega)
    exact picks_mono h (Nat.le_refl _) (fun i z =>
      (cut.all i z.1 (fun e => z.2 (.inr e))).resolve_left (fun g => z.2 (.inl g)))
  let d := t-2*k
  have count : d≤k ∧ 2*d+2≤n-k-1 ∧ k+d≤n-k-1 := by unfold d;omega
  let T := fun (i a : Nat) => Q a ∧ (i<d → Q (mate a))
  have fresh : ∀ i, i<k → ∀g : Nat → Nat, ∃a,T i a ∧ ∀j,j<i → GapApart d i a j (g j) := by
    intro i hi g
    have used : Covered i (fun u => ∃j,j<i ∧ g j=u) := ⟨g,fun _ e => e⟩
    by_cases dbl : i<d
    · have deny := (used.add (used.map mate)).add ((one_cover (mate v)).add (one_cover (n-1)))
      obtain ⟨a,ma,ok⟩ := has_extra pool deny (by omega)
      have ba := cut.bq a ma
      have bn : a≠n-1 := fun e => ok (.inr (.inr e))
      have bm : mate a<n := by unfold mate;split <;> omega
      have nv : mate a≠v := fun e => ok (.inr (.inl (by rw [←e,mate_back])))
      have qa := (cut.all _ bm nv).resolve_left (fun h => cut.miss _ _ h ma
        (J.rsymm _ _ (J.pair ba bm (has_mate a)).1))
      refine ⟨a,⟨ma,fun _ => qa⟩,?_⟩
      intro j hj
      have ne : a≠mate (g j) := fun e => ok (.inl (.inr ⟨_,⟨j,hj,rfl⟩,e.symm⟩))
      exact ⟨fun e => ok (.inl (.inl ⟨j,hj,e.symm⟩)),fun _ => ne,fun _ e => ne (by rw [e,mate_back])⟩
    have other : Covered d (fun u => ∃j,j<d ∧ mate (g j)=u) := ⟨fun j => mate (g j),fun _ e => e⟩
    obtain ⟨a,ma,ok⟩ := has_extra pool (used.add other) (by omega)
    refine ⟨a,⟨ma,fun h => False.elim (dbl h)⟩,?_⟩
    intro j hj
    exact ⟨fun e => ok (.inl ⟨j,hj,e.symm⟩),fun h e => ok (.inr ⟨j,h,e.symm⟩),fun h => False.elim (dbl h)⟩
  obtain ⟨f,hf,inj⟩ := left
  obtain ⟨g,hg,gi⟩ := choose_mixed k d T fresh
  have cross : ∀i j,P i → Q j → J.blue i j := fun i j a b =>
    (J.cover i j (cut.bp _ a) (cut.bq _ b) (cut.sep.ne a b)).resolve_left (cut.miss _ _ a b)
  rw [show t=2*k+d by unfold d;omega]
  refine mixed_blocks (G:=J.swap) count.1 hk f g (fun i hi => cut.bp _ (hf i hi)) inj ?_ gi ?_ ?_
  · exact fun i hi => ⟨cut.bq _ (hg i hi).1,fun e => cut.bq _ ((hg i hi).2 e)⟩
  · exact fun i j hi hj => ⟨cut.sep.ne (hf i hi) (hg j hj).1,fun e => cut.sep.ne (hf i hi) ((hg j hj).2 e)⟩
  intro i hi
  exact ⟨cross _ _ (hf i hi) (hg i hi).1,
    fun _ => J.bsymm _ _ (cross _ _ (hf _ (step_lt hi)) (hg i hi).1),
    fun e => J.bsymm _ _ (cross _ _ (hf _ (step_lt hi)) ((hg i hi).2 e))⟩

theorem cut_third (cut : Cut n J.red v P Q) (degree : MinDegree n d J.red)
    (sp : n+2≤3*d) (space : t+2≤n) (ht : 6≤t) : Has n t J.blue := by
  by_cases big : t/2≤d
  · exact cut_any cut (fun i h => picks_mono (degree i h) big (fun _ z => z)) space ht
  have flip : Cut n J.red v Q P :=
    ⟨cut.right,cut.left,cut.bq,cut.bp,cut.sep.flip,fun i hi ne => (cut.all _ hi ne).symm,
     fun i j a b r => cut.miss j i b a (J.rsymm _ _ r)⟩
  rw [show d=d-1+1 by omega] at degree
  have stock := side_stock cut degree
  have stock' := side_stock flip degree
  rw [show d-1+1=d by omega] at stock stock'
  rcases cutoff_size stock (p:=t/2) (by omega) with left|⟨k,a,b,c,h⟩
  · rcases cutoff_size stock' (p:=t/2) (by omega) with right|⟨k,a,b,c,h⟩
    · rcases big_side cut (k:=t/2) (by omega) with more|more
      · exact cut_long cut more right ht
      exact cut_long flip more left ht
    exact short_side flip c h (by omega) (by omega) b space
  exact short_side cut c h (by omega) (by omega) b space

def threshold (n s : Nat) : Nat := max ((s+1)/2) ((n+4)/3)

theorem low_sharp (dirac : DiracStatement) (weak : WeakStatement)
    (hs : 6≤s) (ht : 6≤t) (space : t+2≤n) (ord : s≤n)
    (nr : ¬ Has n s J.red) (nb : ¬ Has n t J.blue) (triangle : Has n 3 J.red) :
    ∃x, x<n ∧ Covered (threshold n s-1) (Neighbours n J.red x) := by
  apply Classical.byContradiction;intro none
  let d := threshold n s
  have high : n+2≤3*d ∧ s≤2*d := by unfold d threshold;omega
  have degree : MinDegree n d J.red := by
    intro x hx
    rcases pick_or_cover (d-1) (Neighbours n J.red x) with many|few
    · rwa [show d-1+1=d by omega] at many
    exact False.elim (none ⟨x,hx,few⟩)
  have conn : TwoConnected n J.red := by
    refine ⟨by omega,?_⟩
    rintro ⟨v,P,Q,cut⟩
    exact nb (cut_third cut degree high.1 space ht)
  obtain ⟨u,lo,cycle⟩ := dirac _ _ _ J.rsymm conn (by omega) degree
  exact nr (weak _ _ _ J.rsymm high.1 degree triangle _ cycle _ (by omega) (by omega))
end WildCycles.Critical
