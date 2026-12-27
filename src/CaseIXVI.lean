import FirstEndXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

open Critical Degree Folds Track

/-- Case I of the local extension: no exceptional outsider. -/
theorem firstCase (W : Window n m k d D g w u)
    (H : PairedRing (G:=G) C) (top : ∀y,C.Out y → Covered D (Mask G C y))
    (hx : C.Out x) (peak : Picks D (Mask G C x)) (no : ¬ Has n (m+1) G.blue)
    (clear : ∀y,¬ExceptionalBase G C x y) : Has n (2*k+d) G.red := by
  let A := After G C x
  let V := Rest C A
  let J := fun z => V z ∧ A (mate z)
  have stop : Stuck G C := fun ⟨c,_⟩ => no ⟨c⟩
  obtain ⟨R,only⟩ := regions_of C stop hx peak
  have ac : Count D A := ⟨R.size,(top _ hx).map (fun i => C.v (step m i))⟩
  have ring : Count (D+(D+w)) (InTour C) := by
    rw [show D+(D+w)=m by have := W.split;omega]
    exact ⟨⟨C.v,fun i h => ⟨i,h,rfl⟩,C.simple⟩,C.v,fun _ e => e⟩
  have vc : Count (D+w) V := ring.split ac (fun _ z => in_after z)
  have sub : ∀v,V v → InTour C v := fun _ h => h.1
  have sky : ∀a,A a → V (mate a) := by
    intro a ha
    have z : mate a<n := by obtain ⟨i,h,rfl⟩ := in_after ha;exact H i h
    have edge := G.pair (R.ba _ ha) z (has_mate _)
    have old : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 edge.2
    refine ⟨?_,old⟩
    apply Classical.byContradiction
    intro miss
    have out : C.Out (mate a) := ⟨z,fun i hi e => miss ⟨i,hi,e.symm⟩⟩
    obtain ⟨i,hi,eq⟩ := ha
    exact clear _ ⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩
  have iso : ∀a,A a → ¬(A (mate a) ∨ C.Out (mate a)) := by
    intro a ha e
    exact e.elim (fun h => R.av _ h (sky a ha)) (fun h => R.vx _ (sky a ha) h)
  have gate : Gate G A C.Out := by
    refine ⟨fun h t => R.red _ _ h t,?_⟩
    rintro a y ⟨i,hi,rfl⟩ hy _
    exact G.rsymm _ _ (G.otherwise hy.1 (C.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun z => clear y ⟨hy,i,hi,z⟩))
  have ma : MatchTo G J A :=
    ⟨fun _ h => ⟨h.2,(G.pair (R.ba _ h.2) (R.bv _ h.1) (has_mate _).symm).1⟩⟩
  have clean : ∀y,C.Out y → Sep (Mask G C y) (Shifted m (Mask G C x)) := by
    rintro y oy _ blue ⟨i,hi,rfl⟩
    exact clear _ ⟨oy,i,hi,blue.2⟩
  have none : Covered 0 (fun a => A a ∧ ¬V (mate a)) :=
    ⟨id,fun _ e => False.elim (e.2 (sky _ e.1))⟩
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc none
  have cap : Covered w (fun z => V z ∧ ¬J z) :=
    restrict_cov (ec.2.weaken (by omega)) (fun _ h => ⟨h.1,fun v => h.2 ⟨h.1,v⟩⟩)
  have xc : Count k C.Out := ⟨C.outsiders (by have := W.big;omega) (by rw [W.board];omega),
     C.outside_cover (by rw [W.board];omega)⟩
  have bd : ∀z,A z ∨ C.Out z → z<2*((n+1)/2) := by
    intro z h
    have : z<n := h.elim (R.ba _) (fun t => t.1)
    omega
  obtain ⟨s,al⟩ := takeFull ac.1 ac.2
  cases W
  have many := pair_stock (j:=g-u) ac.1 xc.1 R.ax bd iso (by omega)
  obtain ⟨q,p,res,all,len⟩ := residual (b:=w+u) xc many (by omega)
  have inv : Inventory G C A V s q p k D w := ⟨R,al,all,sub,vc.1⟩
  have pa := partners sub vc.1 top no hx peak clean (by omega) res all
  have low : ∀y∈p,DegreeV G V y w := by
    intro y h
    have oy := (all.exacts _).mp (List.mem_append.mpr (.inr h))
    exact minimumRed sub vc.1 oy (top _ oy)
  have ans := inv.red (u:=u) gate ma (fun _ h => h.1) no res cap low pa (by omega)
    len (by omega) (by omega) (by omega)
  rwa [show 2*k+d=D+w+p.length+3*(g-u) by omega]

/-- Every maximum outsider has an exceptional neighbour in a residual game. -/
theorem everyPeak (W : Window n m k d D g w u)
    (H : PairedRing (G:=G) C) (top : ∀y,C.Out y → Covered D (Mask G C y))
    (no : ¬ Has n (m+1) G.blue) (abs : ¬ Has n (2*k+d) G.red)
    (hx : C.Out x) (peak : Picks D (Mask G C x)) : ∃y,ExceptionalBase G C x y := by
  apply Classical.byContradiction
  intro neg
  exact abs (firstCase W H top hx peak no (fun y z => neg ⟨y,z⟩))

#check firstCase
#print axioms Finish.firstCase
#print axioms Finish.everyPeak
end WildCycles.Finish
