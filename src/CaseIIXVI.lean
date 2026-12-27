import SurplusXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

open Critical Degree Folds Track

theorem prepareQ (W : Window n m k d D g w u)
    (pair : PairedRing (G:=G) C) (top : ∀y,C.Out y → Covered D (Mask G C y))
    (hx : C.Out x) (peak : Picks D (Mask G C x)) (no : ¬ Has n (m+1) G.blue)
    (qc : Count N (ExceptionalBase G C x)) (pos : 1≤N) :
    ∃A P V H p q M,Prepared G C A P V (ExceptionalBase G C x) H p q k D N w M u := by
  let A := After G C x
  let V := Rest C A
  let Q := ExceptionalBase G C x
  let P := fun y => C.Out y ∧ ¬Q y
  let H := fun v => V v ∧ ∀y,Q y → G.red y v
  have stop : Stuck G C := fun ⟨c,_⟩ => no ⟨c⟩
  obtain ⟨R,only⟩ := regions_of C stop hx peak
  have ac : Count D A := ⟨R.size,(top _ hx).map (fun i => C.v (step m i))⟩
  have ring : Count (D+(D+w)) (InTour C) := by
    rw [show D+(D+w)=m by have := W.split;omega]
    exact ⟨⟨C.v,fun i h => ⟨i,h,rfl⟩,C.simple⟩,C.v,fun _ e => e⟩
  have vc : Count (D+w) V := ring.split ac (fun _ z => in_after z)
  have sub : ∀v,V v → InTour C v := fun _ h => h.1
  have off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a := by
    intro a ha gone
    have z : mate a<n := by obtain ⟨i,h,rfl⟩ := in_after ha;exact pair i h
    have edge := G.pair (R.ba _ ha) z (has_mate _)
    have old : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 edge.2
    have out : C.Out (mate a) := ⟨z,fun i hi e => gone ⟨⟨i,hi,e.symm⟩,old⟩⟩
    obtain ⟨i,hi,eq⟩ := ha
    exact ⟨⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩,G.rsymm _ _ edge.1⟩
  have xc : Count k C.Out := ⟨C.outsiders (by have := W.big;omega) (by rw [W.board];omega),
     C.outside_cover (by rw [W.board];omega)⟩
  have short : N<k := by
    have left : Covered (k-1) Q := by
      apply restrict_cov (xc.2.erase hx)
      rintro y ⟨oy,i,hi,b⟩
      exact ⟨oy,fun e => no_next C stop hx hi (e ▸ b)⟩
    have := count_le qc.1 left;omega
  have part : ∀y,C.Out y → Q y ∨ P y := by
    intro y h
    by_cases qy : Q y
    · exact .inl qy
    exact .inr ⟨h,qy⟩
  have pc : Count (k-N) P :=
    (show Count (N+(k-N)) C.Out by rwa [show N+(k-N)=k by omega]).split qc (fun _ z => z.1)
  have px : ∀y,P y → C.Out y := fun _ e => e.1
  have cost : Covered N (fun a => A a ∧ ¬V (mate a)) := by
    apply restrict_cov (qc.2.map mate)
    exact fun a h => ⟨_,(off _ h.1 h.2).1,mate_back _⟩
  obtain ⟨M,le,mc⟩ := measure cost
  obtain ⟨_,_,eh,ec⟩ := free_count ac vc mc.2
  have iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)) := by
    intro a ha
    rintro (v|v)
    · exact only _ _ ha v (has_mate _).2 (G.pair (R.ba _ ha) (R.ba _ v) (has_mate _)).2
    exact v.2 (off a ha (fun h => R.vx _ h v.1)).1
  have clean : ∀y,P y → Sep (Mask G C y) (Shifted m (Mask G C x)) := by
    rintro y oy _ blue ⟨i,hi,rfl⟩
    exact oy.2 ⟨oy.1,i,hi,blue.2⟩
  have supply : Picks D H := by
    obtain ⟨f,mem,inj⟩ := peak
    refine ⟨fun i => Hpos (J:=G) C (f i),?_,?_⟩
    · intro i hi
      exact ⟨twin C stop hx (mem _ hi),fun y h => (common_H hx no h (mem _ hi)).2⟩
    intro i j hi hj e
    exact inj _ _ hi hj (H_injective (G:=G) (c:=C) (mem _ hi).1 (mem _ hj).1 e)
  have gate : Gate G A P := by
    refine ⟨fun h t => R.red _ _ h t,?_⟩
    rintro a y ⟨i,hi,rfl⟩ hy _
    exact G.rsymm _ _ (G.otherwise hy.1.1 (C.bound _ (step_lt hi.1)) (hy.1.2 _ (step_lt hi.1))
      (fun z => hy.2 ⟨hy.1,i,hi,z⟩))
  obtain ⟨p,hp⟩ := takeFull pc.1 pc.2
  obtain ⟨q,hq⟩ := takeFull qc.1 qc.2
  have un : ∀z,Q z ∨ P z → C.Out z := fun _ h => h.elim (fun f => f.1) (fun f => f.1)
  have reg : Regions G A V (fun u => Q u ∨ P u) D :=
    ⟨R.size,R.ba,R.bv,fun _ h => (un _ h).1,R.av,fun _ e h => R.ax _ e (un _ h),
      fun _ e h => R.vx _ e (un _ h),R.red⟩
  have data : Scene G A P V Q H p q k D N w M :=
    ⟨reg,gate,hp,hq,fun _ a b => b.2 a,short,pos,ac,supply,fun _ z => z.1,
     fun _ r _ t => t.2 _ r,ec.2.weaken eh⟩
  refine ⟨A,P,V,H,p,q,M,data,le,off,mc,pc,px,qc,iso,fun _ h => minimumRed sub vc.1 h.1
    (top _ h.1),?_,?_,sub,vc⟩
  · have par : n%2=u := by cases W;omega
    exact weakCovered par qc px part (fun _ a h => R.ax _ a h.1) mc
      (fun _ a h => (off _ a h).1) (fun _ h weak => (weakMask sub vc.1 h.1 (top _ h.1) weak).1)
      (fun _ h v => R.vx _ v h.1) le
  intro y h s weak
  apply Classical.byContradiction
  intro neg
  have := pair_capacity no h.1 s.1 hx (has_mate _) (clean _ h) (clean _ s)
    (weakMask sub vc.1 h.1 (top _ h.1) weak).2 (weakMask sub vc.1 s.1 (top _ s.1) neg).2 peak
  cases W
  omega

theorem secondCase (W : Window n m k d D g w u)
    (pair : PairedRing (G:=G) C) (top : ∀y,C.Out y → Covered D (Mask G C y))
    (hx : C.Out x) (peak : Picks D (Mask G C x)) (no : ¬ Has n (m+1) G.blue)
    (qc : Count N (ExceptionalBase G C x)) (base : g<N+u) : Has n (2*k+d) G.red := by
  obtain ⟨_,_,_,_,_,_,_,o⟩ := prepareQ W pair top hx peak no qc
    (by have := W.unit;have := W.positive;omega)
  exact o.second W base

#check secondCase
#print axioms Finish.prepareQ
#print axioms Finish.secondCase
end WildCycles.Finish
