import Endpoint
/-!
We strengthen the matched degree inequality using a third vertex
outside the short blue cycle. The result uses no classical graph
theorem or finite search hypothesis.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Critical
open Split
variable {n m k i j x y z u v s t a b : Nat} {J : Game n} {P Q : Nat → Prop}

/-- Replace two consecutive edges by four, discarding the middle vertex. -/
theorem insert_three (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (hz : U.Out z) (xy : x≠y) (xz : x≠z) (yz : y≠z) (p : J.blue x z)
    (q : J.blue z y) (hi : i<m) (l : J.blue x (U.v i))
    (r : J.blue y (U.v (step m (step m i)))) : Has n (m+2) J.blue := by
  have hm := U.long
  have h := step_lt (step_lt hi)
  let C := U.shift h
  have last : C.v (m-1-1)=U.v i := by
    change U.v (rotateAt m (step m (step m i)) (m-1-1))=U.v i
    congr 1;unfold rotateAt step;split <;> (try split) <;> (try split) <;> omega
  have first : C.v 0=U.v (step m (step m i)) := by
    change U.v (rotateAt m (step m (step m i)) 0)=U.v _
    rw [rotateAt, Nat.add_zero, if_pos h]
  have body : Arc J.swap (InTour U) (m-1) (U.v (step m (step m i))) (U.v i) := by
    refine ⟨by omega,C.v,⟨fun j hj => ⟨_,rot_lt h (by omega : j<m),rfl⟩,
      fun a b ha hb => C.simple a b (by omega) (by omega)⟩,
      fun j hj => C.bound j (by omega),first,last,?_⟩
    intro j hj
    have e := C.link j (by omega)
    rw [show step m j=j+1 by exact if_pos (by omega)] at e
    exact e
  have side := Arc.two (G:=J.swap) (P:=fun u => U.Out u ∧ u≠y) hx.1 hz.1 xz ⟨hx,xy⟩ ⟨hz,yz.symm⟩ p
  have tip := Arc.one (G:=J.swap) (P:=fun u => U.Out u ∧ u=y) hy.1 ⟨hy,rfl⟩
  have arm := side.join tip (fun _ a b => a.2 b.2) q
  have sep : Sep (InTour U) (fun u => (U.Out u ∧ u≠y) ∨ (U.Out u ∧ u=y)) := by
    rintro u ⟨j,hj,e⟩ (g|g) <;> exact g.1.2 j hj e.symm
  have got := (body.join arm sep (J.bsymm _ _ l)).close (by omega) r
  rwa [show m-1+(2+1)=m+2 by omega] at got

/-- At equality every nonpartner red edge at x goes to the ring,
and the next vertex cannot be a red neighbour of y. -/
theorem tight_charge (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (pair : Wild x y) (no : ¬ Has n (m+2) J.blue)
    (cx : Covered a (Neighbours n J.red x)) (cy : Covered b (Neighbours n J.red y))
    (sum : a+b≤m+2) (red : Neighbours n J.red x z) (diff : z≠y) :
    ∃i, i<m ∧ U.v i=z ∧ ¬J.red y (U.v (step m i)) := by
  have h := J.pair hx.1 hy.1 pair
  have ea : Neighbours n J.red x y := ⟨hy.1,pair.2,h.1⟩
  have eb : Neighbours n J.red y x := ⟨hx.1,pair.2.symm,J.rsymm _ _ h.1⟩
  have reduced := cx.erase ea
  have rz : Neighbours n J.red x z ∧ z≠y := ⟨red,diff⟩
  have ha : 1<a := by obtain ⟨_,w⟩ := reduced;obtain ⟨_,lt,_⟩ := w _ rz;omega
  have hb : 0<b := by obtain ⟨_,w⟩ := cy;obtain ⟨_,lt,_⟩ := w _ eb;omega
  have ring : Picks m (InTour U) := ⟨U.v,fun i hi => ⟨i,hi,rfl⟩,U.simple⟩
  obtain ⟨f,hf,inj⟩ := drop_set (p:=b) ring (reduced.erase rz) (by omega)
  have hits : ∀j,j<b → ∃i,i<m ∧ U.v i=f j := fun j hj => (hf j hj).1
  let pos := fun j => if hj : j<b then Classical.choose (hits j hj) else 0
  have spec : ∀j,j<b → pos j<m ∧ U.v (pos j)=f j := by
    intro j hj;unfold pos;rw [dif_pos hj];exact Classical.choose_spec (hits j hj)
  let g := fun j => U.v (step m (pos j))
  have distinct : ∀i j,i<b → j<b → g i=g j → i=j := by
    intro i j hi hj e
    obtain ⟨li,vi⟩ := spec i hi
    obtain ⟨lj,vj⟩ := spec j hj
    have hit := step_inj li lj (U.simple _ _ (step_lt li) (step_lt lj) e)
    exact inj i j hi hj (vi.symm.trans ((congrArg U.v hit).trans vj))
  obtain ⟨j,hj,free⟩ := (cy.erase eb).escape (p:=b) (by omega) g distinct
  obtain ⟨lt,v⟩ := spec j hj
  have hs := step_lt lt
  have ry : ¬ J.red y (U.v (step m (pos j))) :=
    fun r => free ⟨⟨U.bound _ hs,hy.2 _ hs,r⟩,(hx.2 _ hs).symm⟩
  have byy := (J.cover _ _ hy.1 (U.bound _ hs) (hy.2 _ hs)).resolve_left ry
  have rx := (J.cover _ _ hx.1 (U.bound _ lt) (hx.2 _ lt)).resolve_right
    (fun bx => no (insert_pair U hx hy pair.2 h.2 lt bx byy))
  refine ⟨pos j,lt,?_,ry⟩
  apply Classical.byContradiction;intro ne
  have avoid := (hf j hj).2
  rw [←v] at avoid
  exact avoid ⟨⟨⟨U.bound _ lt,hx.2 _ lt,rx⟩,(hy.2 _ lt).symm⟩,ne⟩

/-- The short-side construction with the exact numerical requirements. -/
theorem flexible_side (cut : Cut n J.red v P Q)
    (left : Picks k P) (lim : Covered k P)
    (hk : 2≤k) (lo : 2*k≤t) (up : t≤3*k) (space : t+1≤n) (need : 2*(t-2*k)+2≤n-k-1) :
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

/-- If x sees the whole board in blue, a shorter blue cycle omitting
it must have a blue edge to a different outsider, or red succeeds. -/
theorem no_universal (U : Tour n m J.blue) (hx : U.Out x)
    (wide : n=m+k+1) (hk : 2≤k) (lo : 2*k≤s) (up : s≤3*k)
    (space : s+1≤n) (need : 2*(s-2*k)+2≤m)
    (nr : ¬ Has n s J.red) (nb : ¬ Has n (m+2) J.blue)
    (all : ∀u,u<n → x≠u → J.blue x u) : False := by
  let P := fun u => U.Out u ∧ u≠x
  have supply : Picks k P :=
    drop_set (p:=k) (U.outsiders (k:=k+1) (by omega) (by omega)) (one_cover x) (by omega)
  have bound : Covered k P := by
    have := (U.outside_cover (k:=k+1) (by omega)).erase hx
    rwa [Nat.add_sub_cancel] at this
  have cut : Cut n J.blue x P (InTour U) := by
    refine ⟨?_,⟨U.v 0,0,by have := U.long;omega,rfl⟩,fun _ p => p.1.1,?_,?_,?_,?_⟩
    · obtain ⟨f,h,_⟩ := supply;exact ⟨_,h 0 (by omega)⟩
    · rintro _ ⟨i,hi,rfl⟩;exact U.bound _ hi
    · rintro _ p ⟨i,hi,rfl⟩;exact p.1.2 i hi rfl
    · intro u hu ne
      by_cases inside : InTour U u
      · exact .inr inside
      exact .inl ⟨⟨hu,fun j hj e => inside ⟨j,hj,e.symm⟩⟩,ne⟩
    rintro u _ p ⟨i,hi,rfl⟩ edge
    exact nb (insert_pair U p.1 hx p.2 (J.bsymm _ _ (all u p.1.1 p.2.symm)) hi edge
      (all _ (U.bound _ (step_lt hi)) (hx.2 _ (step_lt hi))))
  exact nr (flexible_side (J:=J.swap) cut supply bound hk lo up space (by omega))

theorem tight_blue_outside (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (pair : Wild x y) (no : ¬ Has n (m+2) J.blue)
    (cx : Covered a (Neighbours n J.red x)) (cy : Covered b (Neighbours n J.red y))
    (sum : a+b≤m+2) (hz : U.Out z) (ne : x≠z) : J.blue x z := by
  by_cases eq : z=y
  · subst z;exact (J.pair hx.1 hy.1 pair).2
  apply (J.cover _ _ hx.1 hz.1 ne).resolve_left;intro r
  obtain ⟨i,hi,e,_⟩ := tight_charge U hx hy pair no cx cy sum ⟨hz.1,ne,r⟩ eq
  exact hz.2 i hi e.symm

theorem tight_next (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (pair : Wild x y) (no : ¬ Has n (m+2) J.blue)
    (cx : Covered a (Neighbours n J.red x)) (cy : Covered b (Neighbours n J.red y))
    (sum : a+b≤m+2) (hi : i<m) (red : J.red x (U.v i)) :
    ¬J.red y (U.v (step m i)) := by
  obtain ⟨j,hj,e,miss⟩ := tight_charge U hx hy pair no cx cy sum
    ⟨U.bound i hi,hx.2 i hi,red⟩ (hy.2 i hi).symm
  rw [U.simple j i hj hi e] at miss
  exact miss

/-- At equality a missing red edge to the ring propagates to its successor.
The extra outsider z is adjacent in blue to both ends of the wild edge. -/
theorem tight_propagates (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (pair : Wild x y) (no : ¬ Has n (m+2) J.blue)
    (cx : Covered a (Neighbours n J.red x)) (cy : Covered b (Neighbours n J.red y))
    (sum : a+b≤m+2) (size : m+3≤n) (hi : i<m) (miss : ¬J.red x (U.v i)) :
    ¬J.red x (U.v (step m i)) := by
  intro r
  obtain ⟨z,hz,diff⟩ := has_extra (U.outsiders (k:=3) (by decide) size)
    ((one_cover x).add (one_cover y)) (by decide)
  have xz : x≠z := fun e => diff (.inl e.symm)
  have yz : y≠z := fun e => diff (.inr e.symm)
  have p := tight_blue_outside U hx hy pair no cx cy sum hz xz
  have q := tight_blue_outside U hy hx ⟨pair.1.symm,pair.2.symm⟩ no cy cx (by omega) hz yz
  have next := tight_next U hx hy pair no cx cy sum (step_lt hi) r
  have lt := step_lt (step_lt hi)
  exact no (insert_three U hx hy hz pair.2 xz yz p (J.bsymm _ _ q) hi
    ((J.cover _ _ hx.1 (U.bound _ hi) (hx.2 _ hi)).resolve_left miss)
    ((J.cover _ _ hy.1 (U.bound _ lt) (hy.2 _ lt)).resolve_left next))

/-- If equality holds and any red edge to the ring is missing at x,
then x sees the entire rest of the board in blue. -/
theorem tight_universal (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (pair : Wild x y) (no : ¬ Has n (m+2) J.blue)
    (cx : Covered a (Neighbours n J.red x)) (cy : Covered b (Neighbours n J.red y))
    (sum : a+b≤m+2) (size : m+3≤n) (hi : i<m) (miss : ¬J.red x (U.v i)) :
    ∀u,u<n → x≠u → J.blue x u := by
  have go : ∀j,j<m → ¬J.red x (U.v (rotateAt m i j)) := by
    intro j
    induction j with
    | zero => intro _;rwa [rotateAt,Nat.add_zero,if_pos hi]
    | succ j ih =>
      intro h
      have hj : j<m := by omega
      have hit := tight_propagates U hx hy pair no cx cy sum size (rot_lt hi hj) (ih hj)
      rw [←rot_step hi hj,show step m j=j+1 by exact if_pos h] at hit
      exact hit
  intro u hu ne
  by_cases inside : InTour U u
  · obtain ⟨j,hj,rfl⟩ := inside
    apply (J.cover _ _ hx.1 hu ne).resolve_left
    let l := if i≤j then j-i else m-i+j
    have bound : l<m := by unfold l;split <;> omega
    have e : rotateAt m i l=j := by unfold rotateAt l;split <;> (try split) <;> omega
    have hit := go l bound
    rwa [e] at hit
  exact tight_blue_outside U hx hy pair no cx cy sum ⟨hu,fun j hj e => inside ⟨j,hj,e.symm⟩⟩ ne

/-- The non-strict counting bound cannot be attained under these size conditions. -/
theorem strict_on_ring (U : Tour n m J.blue) (hx : U.Out x) (hy : U.Out y)
    (pair : Wild x y) (wide : n=m+k+1) (hk : 2≤k) (lo : 2*k≤s) (up : s≤3*k)
    (space : s+1≤n) (need : 2*(s-2*k)+2≤m)
    (nr : ¬ Has n s J.red) (nb : ¬ Has n (m+2) J.blue)
    (cx : Covered a (Neighbours n J.red x)) (cy : Covered b (Neighbours n J.red y)) :
    m+3≤a+b := by
  apply Nat.le_of_not_gt;intro small
  have sum : a+b≤m+2 := by omega
  have size : m+3≤n := by omega
  have hi : 0<m := by have := U.long;omega
  by_cases r : J.red x (U.v 0)
  · have miss := tight_next U hx hy pair nb cx cy sum hi r
    exact no_universal U hy wide hk lo up space need nr nb
      (tight_universal U hy hx ⟨pair.1.symm,pair.2.symm⟩ nb cy cx (by omega) size (step_lt hi) miss)
  exact no_universal U hx wide hk lo up space need nr nb
    (tight_universal U hx hy pair nb cx cy sum size hi r)

/-- For any avoiding colouring at the regular order, a blue (t-2)-cycle
omitting a wild pair forces the stronger red degree sum for the pair. -/
theorem strict_at_target (hs : 14≤s) (ht : s+2≤t) {G : Game (target s t)}
    (nr : ¬ Has (target s t) s G.red) (nb : ¬ Has (target s t) t G.blue)
    (U : Tour (target s t) (t-2) G.blue) (hx : U.Out x) (hy : U.Out (mate x))
    (cx : Covered a (Neighbours (target s t) G.red x))
    (cy : Covered b (Neighbours (target s t) G.red (mate x))) : t+1≤a+b := by
  have no : ¬ Has (target s t) (t-2+2) G.blue := by
    rwa [show t-2+2=t by omega]
  have wide : target s t=t-2+thirds s+1 := by unfold target;split <;> omega
  have hit := strict_on_ring U hx hy (has_mate x) wide (by unfold thirds;omega)
    (by unfold thirds;omega) (by unfold thirds;omega) (by unfold thirds at wide;omega)
    (by unfold thirds;omega) nr no cx cy
  omega

theorem strict_wild_sum (hs : 14≤s) (ht : s+2≤t)
    (drop : cost (t-2) s+2≤target s t) {G : Game (target s t)} (bad : Obstruction s t G)
    (hx : x<target s t) (hy : mate x<target s t)
    (cx : Covered a (Neighbours (target s t) G.red x))
    (cy : Covered b (Neighbours (target s t) G.red (mate x))) : t+1≤a+b := by
  obtain ⟨U,p,q⟩ := pair_omission bad.blue (by omega) drop hx hy
  exact strict_at_target hs ht bad.nr bad.nb U p q cx cy

def StrongPair (n t : Nat) (G : Game n) (x : Nat) : Prop :=
  Picks 2 (Neighbours n G.red x) ∧ Picks (t-t/2+2) (Neighbours n G.red (mate x)) ∧
  ∀v,v<n → mate v<n → ∀a b,Covered a (Neighbours n G.red v) →
    Covered b (Neighbours n G.red (mate v)) → t+1≤a+b

theorem strong_pair (hs : 14≤s) (ht : s+2≤t)
    (drop : cost (t-2) s+2≤target s t) {G : Game (target s t)} (bad : Obstruction s t G)
    (marked : Marked (target s t) t G x) : StrongPair (target s t) t G x := by
  refine ⟨?_,?_,fun _ a b _ _ c d => strict_wild_sum hs ht drop bad a b c d⟩
  · rcases pick_or_cover 1 (Neighbours (target s t) G.red x) with enough|little
    · exact enough
    obtain ⟨U,hx,hy⟩ := marked.shorter
    have no : ¬ Has (target s t) (t-2+2) G.blue := by
      rw [show t-2+2=t by omega];exact bad.nb
    have wide : target s t=t-2+thirds s+1 := by unfold target;split <;> omega
    apply False.elim
    apply no_universal U hx wide (by unfold thirds;omega) (by unfold thirds;omega)
      (by unfold thirds;omega) (by unfold thirds at wide;omega) (by unfold thirds;omega) bad.nr no
    intro u hu ne
    have w := G.pair hx.1 hy.1 (has_mate x)
    by_cases eq : u=mate x
    · exact eq.symm ▸ w.2
    have c := little.erase (x:=mate x) ⟨hy.1,(has_mate x).2,w.1⟩
    apply (G.cover _ _ hx.1 hu ne).resolve_left;intro h
    obtain ⟨_,p⟩ := c
    obtain ⟨i,hi,_⟩ := p _ ⟨⟨hu,ne,h⟩,eq⟩
    omega
  rcases pick_or_cover (t-t/2+1) (Neighbours (target s t) G.red (mate x)) with enough|little
  · exact enough
  have := strict_wild_sum hs ht drop bad marked.low.1 marked.paired marked.low.2 little
  omega

def StrongOdd : Prop := ∀s t, 14≤s → s+2≤t → t<stepIX s → target s t%2=1 →
    cost (t-2) s+2≤target s t →
    ∃side : Bool, ∀G : Game (target s t), Obstruction s t G →
      Maximal (s:=s) (t:=t) side G → ∀x y, TwoLow s t G x y → Marked (target s t) t G x →
        StrongPair (target s t) t G x → False

theorem strong_odd_iff : StrongOdd ↔ RestrictedOdd := by
  constructor
  · intro strong s t hs ht near odd drop
    obtain ⟨side,done⟩ := strong s t hs ht near odd drop
    exact ⟨side,fun G bad sat x y low mark => done G bad sat x y low mark
      (strong_pair hs ht drop bad mark)⟩
  intro old s t hs ht near odd drop
  obtain ⟨side,done⟩ := old s t hs ht near odd drop
  exact ⟨side,fun G bad sat x y low mark _ => done G bad sat x y low mark⟩

end WildCycles.Critical

namespace WildCycles
open Critical
theorem strict_endpoint_iff (d : DiracStatement) (w : WeakStatement) :
    Remainder ↔ Tests10to12 ∧ Tests13 ∧ Tests14 14 ∧ FiveAfter14 ∧ StrongOdd := by
  rw [strong_odd_iff,endpoint_iff d w]

theorem formula_from_strict (d : DiracStatement) (w : WeakStatement)
    (a : Tests10to12) (b : Tests13) (c : Tests14 14)
    (f : FiveAfter14) (o : StrongOdd) : FullFormula :=
  from_remainder ((strict_endpoint_iff d w).mpr ⟨a,b,c,f,o⟩)

#check strict_at_target
#check strict_wild_sum
#print StrongPair
#print StrongOdd
#check strict_endpoint_iff
#check formula_from_strict
#print axioms Critical.insert_three
#print axioms Critical.tight_charge
#print axioms Critical.tight_propagates
#print axioms Critical.strict_on_ring
#print axioms Critical.strict_at_target
#print axioms Critical.strict_wild_sum
#print axioms Critical.strong_pair
#print axioms Critical.strong_odd_iff
#print axioms strict_endpoint_iff
#print axioms formula_from_strict
end WildCycles
