import PoolXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem capped_two
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (large : 4≤D)
    (qc : Count q Q) (qx : ∀u,Q u → X u) (pos : 1≤q)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u) :
    Edges G A V Q q w 2 := by
  by_cases some : ∃y,Q y ∧ ¬A (mate y)
  · obtain ⟨y,hy,free⟩ := some
    have cost : Covered (q-1) (fun u => A u ∧ ¬V (mate u)) := by
      apply restrict_cov ((qc.2.erase hy).map mate)
      rintro u ⟨a,b⟩
      exact ⟨mate u,⟨(off _ a b).1,fun e => free (by rw [←e,mate_back];exact a)⟩,mate_back _⟩
    obtain ⟨f,row,a,b,z,u,i,l,ab,zu,left,right⟩ :=
      choose_ends R only miss large qx qc.1 pos (fun _ => qc.2) off
    exact ⟨f,a,b,z,u,i,l,_,row,ab,zu,left,right,lock_count ac vc cost a b,.inl (by omega)⟩
  have every : ∀y,Q y → A (mate y) := fun y h => Classical.byContradiction (fun g => some ⟨y,h,g⟩)
  have cost : Covered q (fun u => A u ∧ ¬V (mate u)) := by
    apply restrict_cov (qc.2.map mate)
    exact fun u h => ⟨mate u,(off u h.1 h.2).1,mate_back _⟩
  obtain ⟨E,_,cap,pool⟩ := free_count ac vc cost
  obtain ⟨f,mem,inj⟩ := qc.1
  have row : Row Q q f := ⟨mem,inj⟩
  let a := mate (f 0)
  have x := qx _ (mem 0 pos)
  have ha : A a := every _ (mem 0 pos)
  have left : Arm G A V (f 0) a a 1 :=
    ⟨ha,(G.pair (R.bx _ x) (R.ba _ ha) (has_mate _)).1,.inl ⟨rfl,rfl⟩⟩
  have budget : ∀b,Covered (w+q+1) (Loose A V a b) := by
    intro b
    apply restrict_cov ((pool.2.weaken cap).add (one_cover (mate b)))
    rintro v ⟨h,no|e|e⟩
    · exact .inl ⟨h,no⟩
    · exact False.elim (R.vx _ h (by rw [←mate_back v,e];unfold a;rw [mate_back];exact x))
    exact .inr (by rw [←e,mate_back])
  have last := mem (q-1) (by omega)
  by_cases two : 2≤q
  · let b := mate (f (q-1))
    have hb : A b := every _ last
    have ne : a≠b := fun e => by have := inj 0 (q-1) pos (by omega) (mate_inj e);omega
    have right : Arm G A V (f (q-1)) b b 1 :=
      ⟨hb,(G.pair (R.bx _ (qx _ last)) (R.ba _ hb) (has_mate _)).1,.inl ⟨rfl,rfl⟩⟩
    exact ⟨f,a,b,a,b,1,1,_,row,ne,ne,left,right,budget b,.inl (by omega)⟩
  have trip : Picks 3 (fun b => A b ∧ V (mate b)) := by
    apply picks_mono (drop_set (p:=3) ac.1 cost (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨t.1,u⟩)⟩
  obtain ⟨b,z,l,ne,right,bz⟩ := arm_small R large trip (miss _ (qx _ last)) a
  refine ⟨f,a,b,a,z,1,l,_,row,ne.symm,?_,left,right,budget b,.inl (by omega)⟩
  intro e
  rcases bz with h|h
  · exact ne (h.symm.trans e.symm)
  exact only _ _ right.1 ha ne (by
    have edge := (G.pair (R.ba _ right.1) (by rw [←h,←e];exact R.ba _ ha) (has_mate b)).2
    rwa [←h,←e] at edge)

theorem capped_one (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (cap : Cap G m D)
    (many : Picks D (Mask G c x)) (large : 4≤D)
    (qc : Count q (ExceptionalBase G c x)) (pos : 1≤q) (room : 3*D<m)
    (cost : Covered q (fun u => After G c x u ∧ ¬Rest c (After G c x) (mate u)))
    (ac : Count D (After G c x)) (vc : Count (D+w) (Rest c (After G c x))) :
    Edges G (After G c x) (Rest c (After G c x)) (ExceptionalBase G c x) q w 1 := by
  obtain ⟨f,mem,inj⟩ := qc.1
  have joint := (choice_or_pin hx no cap many (by omega) (cap c) (by omega)
    (mem 0 pos) (mem (q-1) (by omega))).resolve_right (fun h => by omega)
  obtain ⟨i,v,j,u,⟨hi,hv,ri⟩,⟨hj,hu,rj⟩,ne,vu⟩ := joint
  let a := c.v (step m i)
  let b := c.v (step m j)
  have ab : a≠b := fun e => ne (step_inj hi.1 hj.1 (c.simple _ _ (step_lt hi.1) (step_lt hj.1) e))
  exact ⟨f,a,b,v,u,2,2,_,⟨mem,inj⟩,ab,vu,⟨⟨_,hi,rfl⟩,hv.2,.inr ⟨rfl,hv.1,ri⟩⟩,
    ⟨⟨_,hj,rfl⟩,hu.2,.inr ⟨rfl,hu.1,rj⟩⟩,lock_count ac vc cost a b,.inr (by omega)⟩


theorem capped_none (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (cap : Cap G m D)
    (many : Picks D (Mask G c x)) (large : 4≤D) (extra : D<w)
    (cost : Covered 0 (fun u => After G c x u ∧ ¬Rest c (After G c x) (mate u)))
    (ac : Count D (After G c x)) (vc : Count (D+w) (Rest c (After G c x))) :
    Edges G (After G c x) (Rest c (After G c x)) (fun v => v=x) 1 w 1 := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have av : Sep A V := fun _ h t => t.2 h
  have touch : ∃a v,A a ∧ V v ∧ G.red x v ∧ G.red a v := by
    obtain ⟨i,hi⟩ := first_at many (by omega)
    by_cases fixed : Fixed G c x i
    · obtain ⟨j,hj,ne⟩ := has_extra many (one_cover i) (by omega)
      exact ⟨_,_,⟨j,hj,rfl⟩,twin c stop hx hi,fixed_x hx hi fixed,fixed_red hx stop hi fixed hj (Ne.symm ne)⟩
    obtain ⟨v,hv,avoid⟩ := has_extra vc.1
      ((missed hx (cap c _ hx)).add (open_cost hx stop cap hi fixed)) (by omega)
    exact ⟨_,v,⟨_,hi,rfl⟩,hv,Classical.byContradiction (fun h => avoid (.inl ⟨hv.1,h⟩)),
      Classical.byContradiction (fun h => avoid (.inr ⟨hv,h⟩))⟩
  obtain ⟨a,z,ha,hz,xz,az⟩ := touch
  obtain ⟨b,hb,ab⟩ := has_extra ac.1 (one_cover a) (by omega)
  have xb : G.red x b := by
    obtain ⟨i,hi,rfl⟩ := hb
    exact G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1)) (no_next c stop hx hi)
  exact ⟨fun _ => x,a,b,z,b,2,1,_,⟨fun _ _ => rfl,by intro i j hi hj;omega⟩,Ne.symm ab,
    fun e => av _ (e.symm ▸ hb) hz,⟨ha,xz,.inr ⟨rfl,hz,az⟩⟩,⟨hb,xb,.inl ⟨rfl,rfl⟩⟩,
    lock_count ac vc cost a b,.inl (by omega)⟩

#print axioms Track.capped_two
#print axioms Track.capped_one
#print axioms Track.capped_none
end WildCycles.Track
