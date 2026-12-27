import High
import Turn
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WildCycles.Split
variable {n k m i j x y a b r p d : Nat} {G : Game n} {P Q W X Y : Nat → Prop}

theorem grouped (stock : Picks k X) (cover : ∀u,X u → P u ∨ Q u) :
    ∃ p f, p≤k ∧ Row X k f ∧ (∀i,i<p → P (f i)) ∧ (∀i,p≤i → i<k → Q (f i)) := by
  obtain ⟨p,hp,low,endp⟩ := upto (fun v => X v ∧ P v) k
  have high : Picks (k-p) (fun v => X v ∧ ¬P v) := by
    rcases endp with eq|few
    · rw [eq,Nat.sub_self]; exact ⟨id,by intro i hi;omega,by intro i j hi;omega⟩
    · apply picks_mono (drop_set (p:=k-p) stock few (by omega)) (Nat.le_refl _)
      rintro u ⟨a,b⟩
      exact ⟨a,fun e => b ⟨a,e⟩⟩
  obtain ⟨f,hf,inj⟩ := low
  obtain ⟨g,hg,uni⟩ := high
  let z := fun i => if i<p then f i else g (i-p)
  refine ⟨p,z,hp,⟨?_,?_⟩,?_,?_⟩
  · intro i hi;unfold z;split
    · exact (hf _ (by omega)).1
    · exact (hg _ (by omega)).1
  · intro i j hi hj e
    unfold z at e; split at e <;> split at e
    · exact inj _ _ (by omega) (by omega) e
    · exact False.elim ((hg (j-p) (by omega)).2 (e ▸ (hf i (by omega)).2))
    · exact False.elim ((hg (i-p) (by omega)).2 (e.symm ▸ (hf j (by omega)).2))
    · have := uni _ _ (by omega) (by omega) e;omega
  · intro i hi;unfold z;rw [if_pos hi]; exact (hf _ hi).2
  · intro i hi hj;unfold z;rw [if_neg (by omega)]
    obtain ⟨a,b⟩ := hg (i-p) (by omega)
    exact (cover _ a).resolve_left b

/-- Two prescribed gaps use universally available pairs. A second such
pair is protected only when there will actually be a second crossing. -/
theorem supply_gaps (_hk : 2≤k) (p : Nat) (R : Nat → Nat → Prop)
    (u v : Nat) (ne : u≠v) (common : ∀i,i<k → R i u ∧ R i v)
    (stock : ∀i,i<k → i≠0 → i≠p → Picks k (R i)) :
    ∃g, Row (fun _ => True) k g ∧ ∀i,i<k → R i (g i) := by
  let W := fun i z => R i z ∧ (i<p → p<k → z≠v)
  have fresh : ∀i,i<k → ∀g : Nat → Nat, (∀j,j<i → W j (g j)) →
      ∃z,W i z ∧ ∀j,j<i → z≠g j := by
    intro i hi g h
    by_cases zero : i=0
    · exact ⟨u,⟨(common _ hi).1,fun _ _ => ne⟩,by intro j hj;omega⟩
    by_cases cut : i=p
    · subst i;exact ⟨v,⟨(common _ hi).2,by intro;omega⟩,
        fun j hj => Ne.symm ((h _ hj).2 hj hi)⟩
    by_cases future : i<p ∧ p<k
    · obtain ⟨z,a,b⟩ := has_extra (stock _ hi zero cut) ((one_cover v).add (used_cov g i)) (by omega)
      exact ⟨z,⟨a,fun _ _ e => b (.inl e)⟩,fun j hj e => b (.inr ⟨j,hj,e.symm⟩)⟩
    obtain ⟨z,a,b⟩ := has_extra (stock _ hi zero cut) (used_cov g i) hi
    exact ⟨z,⟨a,fun l r => False.elim (future ⟨l,r⟩)⟩,fun j hj e => b ⟨j,hj,e.symm⟩⟩
  have go : ∀h,h≤k → ∃g, Row (fun _ => True) h g ∧ ∀i,i<h → W i (g i) := by
    intro h
    induction h with
    | zero => intro _;exact ⟨id,⟨by intros;trivial,by intro i j hi;omega⟩,by intro i hi;omega⟩
    | succ h ih =>
      intro le
      obtain ⟨g,rg,ok⟩ := ih (by omega)
      obtain ⟨z,hz,free⟩ := fresh h le g ok
      refine ⟨snocAt g h z,⟨by intros;trivial,?_⟩,?_⟩
      · intro i j hi hj e; unfold snocAt at e;split at e <;> split at e
        · exact rg.inj _ _ (by omega) (by omega) e
        · exact False.elim (free _ (by omega) e.symm)
        · exact False.elim (free _ (by omega) e)
        · omega
      intro i hi;unfold snocAt;split
      · exact ok i (by omega)
      · rw [show i=h by omega];exact hz
  obtain ⟨g,h,u⟩ := go k (Nat.le_refl _)
  exact ⟨g,h,fun i hi => (u _ hi).1⟩

def prev (k i : Nat) := if i=0 then k-1 else i-1

def touches (G : Game n) (x y : Nat) := ∀z,z/2=y → G.red x z

theorem two_tables (hk : 2≤k) (hd : d≤k) (stock : Picks k X) (bound : ∀x,X x → x<n)
    (pairs : ∀y,Y y → y<n/2 ∧ ∀x,X x → x/2≠y)
    (low : Picks k P) (high : Picks k Q) (pl : ∀y,P y → Y y) (qh : ∀y,Q y → Y y)
    (both : ∀x,X x → (∀y,P y → touches G x y) ∨ (∀y,Q y → touches G x y))
    (free : Picks 2 (fun y => Y y ∧ ∀ x,X x → touches G x y)) :
    Has n (2*k+d) G.red := by
  obtain ⟨p,f,_,rf,h1,h2⟩ := grouped stock both
  let x := fun i => f (prev k i)
  have pos : ∀ i,i<k → prev k i<k := by intro i hi;unfold prev;split <;> omega
  have rx : Row X k x := by
    refine ⟨fun i hi => rf.mem _ (pos i hi),?_⟩
    intro i j hi hj e
    have := rf.inj _ _ (pos _ hi) (pos _ hj) e
    unfold prev at this;split at this <;> split at this <;> omega
  have next : ∀i,i<k → x (step k i)=f i := by
    intro i hi;unfold x;rw [show prev k (step k i)=i by unfold prev step;split <;> split <;> omega]
  let R := fun i y => Y y ∧ touches G (x i) y ∧ touches G (f i) y
  obtain ⟨a,b,ha,hb,ab⟩ := two_points free (by omega)
  have ok : ∀i,i<k → R i a ∧ R i b := by
    intro i hi
    exact ⟨⟨ha.1,ha.2 _ (rx.mem _ hi),ha.2 _ (rf.mem _ hi)⟩,
      ⟨hb.1,hb.2 _ (rx.mem _ hi),hb.2 _ (rf.mem _ hi)⟩⟩
  have rich : ∀i,i<k → i≠0 → i≠p → Picks k (R i) := by
    intro i hi zero other
    by_cases left : i<p
    · exact picks_mono low (Nat.le_refl _) (fun y h => ⟨pl _ h,h1 _ (by unfold prev;split <;> omega) _ h,
        h1 i left _ h⟩)
    exact picks_mono high (Nat.le_refl _) (fun y h =>
      ⟨qh _ h,h2 _ (by unfold prev;split <;> omega) (pos _ hi) _ h,h2 i (by omega) hi _ h⟩)
  obtain ⟨y,ry,h⟩ := supply_gaps hk p R a b ab ok rich
  refine block_cycle hd hk x y (fun i hi => bound _ (rx.mem _ hi)) rx.inj ?_ ry.inj ?_ ?_
  · intro i hi;have := (pairs _ (h _ hi).1).1;omega
  · intro i j hi hj;have := (pairs _ (h _ hj).1).2 _ (rx.mem _ hi);omega
  · intro i hi
    rw [next _ hi]
    have w := (h i hi).2
    exact ⟨w.1 _ (by omega),G.rsymm _ _ (w.2 _ (by omega)),G.rsymm _ _ (w.2 _ (by omega))⟩

end WildCycles.Split
