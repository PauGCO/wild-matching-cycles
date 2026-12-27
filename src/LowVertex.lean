import PairDrop
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace WildCycles.Critical
open Split
variable {n s t k v x : Nat} {J : Game n} {P Q : Nat → Prop} {E : Adj}

theorem big_side (cut : Cut n E v P Q) (space : 2*k+2≤n) :
    Picks (k+1) P ∨ Picks (k+1) Q := by
  rcases pick_or_cover k P with h|a
  · exact .inl h
  rcases pick_or_cover k Q with h|b
  · exact .inr h
  obtain ⟨i,hi,free⟩ := ((a.add b).add (one_cover v)).miss (n:=n) (by omega)
  exact False.elim (free (.inl (cut.all _ hi (fun e => free (.inr e)))))

theorem cut_long (cut : Cut n J.red v P Q)
    (left : Picks (t/2+1) P) (right : Picks (t/2) Q)
    (ht : 6≤t) : Has n t J.blue := by
  obtain ⟨g,mg,ig⟩ := right
  have hg : Row Q (t/2) g := ⟨mg,ig⟩
  have cross : ∀i j,P i → Q j → J.blue i j := fun i j a b =>
    (J.cover i j (cut.bp _ a) (cut.bq _ b) (cut.sep.ne a b)).resolve_left (cut.miss _ _ a b)
  by_cases par : t%2=0
  · obtain ⟨f,mf,fi⟩ := left
    have hf : Row P (t/2) f := ⟨fun i hi => mf i (by omega),fun i j a b => fi i j (by omega) (by omega)⟩
    have cyc := even_ring (G:=J.swap) (by omega) hf hg cut.sep cut.bp cut.bq
      (fun i hi => ⟨cross _ _ (hf.mem i hi) (hg.mem i hi),
        J.bsymm _ _ (cross _ _ (hf.mem _ (step_lt hi)) (hg.mem i hi))⟩)
    rwa [show 2*(t/2)=t by omega] at cyc
  obtain ⟨x,hx,avoid⟩ := has_extra left ((one_cover (mate v)).add (one_cover (n-1))) (by omega)
  have sx := cut.bp _ hx
  have sy : mate x<n := by
    have ne : x≠n-1 := fun e => avoid (.inr e)
    unfold mate;split <;> omega
  have pair := J.pair sx sy (has_mate x)
  have hy : P (mate x) := (cut.all _ sy (fun h => avoid (.inl (by rw [←h,mate_back])))).resolve_right
    (fun q => cut.miss _ _ hx q pair.1)
  obtain ⟨f,hf,a,b⟩ := Bridge.ordering left (by omega) hx hy (has_mate _).2
  rw [show t/2+1-1=t/2 by omega] at b
  have cyc := odd_ring (G:=J.swap) (by omega) hf hg cut.sep cut.bp cut.bq
    (fun i hi => ⟨cross _ _ (hf.mem i (by omega)) (hg.mem i hi),
        J.bsymm _ _ (cross _ _ (hf.mem (i+1) (by omega)) (hg.mem i hi))⟩)
    (by rw [a,b];exact J.bsymm _ _ pair.2)
  rwa [show 2*(t/2)+1=t by omega] at cyc

theorem cut_any (cut : Cut n J.red v P Q) (degree : MinDegree n (t/2) J.red)
    (space : t+2≤n) (ht : 6≤t) : Has n t J.blue := by
  have flip : Cut n J.red v Q P :=
    ⟨cut.right,cut.left,cut.bq,cut.bp,cut.sep.flip,fun i hi ne => (cut.all _ hi ne).symm,
     fun i j a b r => cut.miss j i b a (J.rsymm _ _ r)⟩
  rw [show t/2=t/2-1+1 by omega] at degree
  rcases big_side cut (k:=t/2) (by omega) with left|right
  · apply cut_long cut left _ ht
    simpa only [show t/2-1+1=t/2 by omega] using side_stock flip degree
  apply cut_long flip right _ ht
  simpa only [show t/2-1+1=t/2 by omega] using side_stock cut degree

theorem dense_any (dirac : DiracStatement) (weak : WeakStatement)
    (hs : 14≤s) (ht : s+2≤t) {G : Game (target s t)} (bad : Obstruction s t G) :
    ¬MinDegree (target s t) (t/2) G.red := by
  intro degree
  have sz : t+2≤target s t ∧ target s t+2≤3*(t/2) := by
    unfold target thirds;split <;> omega
  have conn : TwoConnected (target s t) G.red := by
    refine ⟨by omega,?_⟩
    rintro ⟨v,P,Q,cut⟩
    exact bad.nb (cut_any cut degree sz.1 (by omega))
  obtain ⟨u,lo,cycle⟩ := dirac _ _ _ G.rsymm conn (by omega) degree
  exact bad.nr (weak _ _ _ G.rsymm sz.2 degree (bad.redLengths 3 (by decide) (by omega))
    _ cycle _ (by omega) (by omega))

def Five (s t : Nat) : Prop :=
  Tie s t ∨ (s=t ∧ s%3=1) ∨ (t=s+1 ∧ s%3=2) ∨ (t=s+2 ∧ s%3=0)

theorem arithmetic_five (hs : 14≤s) (ht : s≤t) :
    Five s t ↔ Exceptional s t ∧ (t<s+2 ∨ (t=s+2 ∧ s%3=0)) := by
  by_cases near : t≤s+2
  · have c : t=s ∨ t=s+1 ∨ t=s+2 := by omega
    have d : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
    rcases c with rfl|rfl|rfl <;> rcases d with d|d|d <;>
      unfold Five Exceptional Tie target thirds <;> split <;> omega
  unfold Five Exceptional Tie;omega

theorem price_two (hs : 14≤s) (ht : s≤t) (e : Exceptional s t) :
    cost (t-2) s + 2 ≤ target s t ↔ ¬Five s t := by
  constructor
  · intro l five
    unfold Five Tie at five
    rcases five with ((⟨rfl,j⟩|⟨rfl,j⟩)|⟨rfl,j⟩|⟨rfl,j⟩|⟨rfl,j⟩) <;>
      unfold cost answer target thirds at l <;>
      split at l <;> (try split at l) <;> (try split at l) <;> (try split at l) <;> omega
  intro h
  have g : ¬(t<s+2 ∨ (t=s+2 ∧ s%3=0)) := fun l => h ((arithmetic_five hs ht).mpr ⟨e,l⟩)
  by_cases eq : t=s+2
  · subst t
    have ne : s%3≠0 := fun p => g (.inr ⟨rfl,p⟩)
    rw [Nat.add_sub_cancel]
    unfold cost answer target thirds
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  exact sum_drop (by omega) (by omega)

def Low (n t : Nat) (E : Adj) (x : Nat) : Prop :=
  x<n ∧ Covered (t/2-1) (Neighbours n E x)

theorem compulsory (low : Low n t J.red x) (no : ¬ Has n t J.blue)
    (U : Tour n (t-1) J.blue) : InTour U x := by
  apply Classical.byContradiction;intro absent
  have hx : U.Out x := ⟨low.1,fun i hi e => absent ⟨i,hi,e.symm⟩⟩
  have l := U.long
  have h := opposite (J:=J.swap) U hx no (D:=t/2-1)
    (restrict_cov low.2 (fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩))
  omega

theorem high_mate (hs : 14≤s) (drop : cost (t-2) s + 2 ≤ target s t) (ht : s≤t)
    {G : Game (target s t)} (bad : Obstruction s t G) (low : Low (target s t) t G.red x)
    (hy : mate x<target s t) :
    Picks (t-t/2+1) (Neighbours (target s t) G.red (mate x)) := by
  rcases pick_or_cover (t-t/2) (Neighbours (target s t) G.red (mate x)) with h|q
  · exact h
  obtain ⟨U,hx,hy⟩ := pair_omission bad.blue (by omega) drop low.1 hy
  have no : ¬ Has (target s t) (t-2+2) G.blue := by
    rw [show t-2+2=t by omega];exact bad.nb
  have := sum_on_ring U hx hy (has_mate x) no low.2 q
  omega
end WildCycles.Critical
