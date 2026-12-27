import LongSeedXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem capped_peak
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : m=3*D+1)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (large : 3≤D) (size : n=m+k) (small : 2≤k) (bound : k≤D+1) (localb : LocalCap G c x D) :
    Has n (2*k+D) G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have xs : Picks k c.Out := c.outsiders (by omega) (by omega)
  have all : Picks m (InTour c) := ⟨c.v,fun i h => ⟨_,h,rfl⟩,c.simple⟩
  have ac : Covered D A := (top _ hx).map (fun i => c.v (step m i))
  have vs : Picks (2*D+1) V := drop_set all ac (by omega)
  have cap : ∀u,c.Out u → Covered D (Avoid G V u) :=
    fun _ h => restrict_cov (missed h (top _ h)) (fun _ t => ⟨t.1.1,t.2⟩)
  have rich : ∀y,c.Out y → ¬Q y → ∀v,A v → G.red y v := by
    rintro y oy good _ ⟨i,hi,rfl⟩
    exact G.otherwise oy.1 (c.bound _ (step_lt hi.1)) (oy.2 _ (step_lt hi.1))
      (fun e => good ⟨oy,_,hi,e⟩)
  have plain : ¬Q x := by rintro ⟨_,i,h,b⟩;exact no_next c stop hx h b
  by_cases prize : ∃a,A a ∧ Covered D (Avoid G V a)
  · obtain ⟨a,ha,ca⟩ := prize
    exact elite_end R large xs vs small bound (fun _ h => h.1) (fun _ h => in_after h)
      top ha ca hx (rich _ hx plain)
  have fixed : ∀i,Mask G c x i → Fixed G c x i :=
    fun _ hi => Classical.byContradiction (fun h => prize ⟨_,⟨_,hi,rfl⟩,local_cost hx stop localb hi h⟩)
  have tight : ∀u,Q u → Covered (D-1) (Avoid G V u) := by
    rintro u ⟨ou,j,hj,b⟩
    have once : Spoke G c u (c.v (step m j)) := ⟨⟨_,step_lt hj.1,rfl⟩,b⟩
    apply restrict_cov ((spokes_cov c (top _ ou)).erase once)
    intro v h
    exact ⟨⟨h.1.1,(G.cover _ _ ou.1 h.1.1.bd (ou.ne h.1.1)).resolve_left h.2⟩,
      fun e => h.1.2 ⟨_,hj,e.symm⟩⟩
  have scarce : ∀y z,c.Out y → c.Out z → y≠x → z≠x → z≠y → ¬Q y → Q z := by
    intro y z hy hz yx zx zy py
    apply Classical.byContradiction;intro pz
    have cv : Covered (k-1-1-1) Q := by
      have cnt := c.outside_cover (k:=k) (by omega)
      apply restrict_cov (((cnt.erase hx).erase (x:=y) ⟨hy,yx⟩).erase (x:=z) ⟨⟨hz,zx⟩,zy⟩)
      exact fun _ h => ⟨⟨⟨h.1,by rintro rfl;contradiction⟩,by rintro rfl;contradiction⟩,
        by rintro rfl;contradiction⟩
    have cost : Covered (k-1-1-1) (fun a => A a ∧ ¬V (mate a)) := by
      apply restrict_cov (cv.map mate)
      intro a t
      have bd : mate a<n := by obtain ⟨i,h,e⟩ := in_after t.1;rw [←e];exact H _ h
      have edge := G.pair (R.ba _ t.1) bd (has_mate _)
      have old : ¬A (mate a) := fun h => only _ _ t.1 h (has_mate _).2 edge.2
      have out : c.Out (mate a) := ⟨bd,fun i hi e => t.2 ⟨⟨i,hi,e.symm⟩,old⟩⟩
      obtain ⟨i,hi,eq⟩ := t.1
      exact ⟨mate a,⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩,mate_back _⟩
    apply prize
    apply elite hx no width many (top _ hx) (by omega) localb
    apply picks_mono (drop_set (p:=2) R.size cost (by omega)) (Nat.le_refl _)
    exact fun _ h => ⟨h.1,Classical.byContradiction (fun e => h.2 ⟨h.1,e⟩)⟩
  obtain ⟨y,hy,yx,rest⟩ :
      ∃y,c.Out y ∧ y≠x ∧ ∀u,c.Out u → u≠x → u≠y → Covered (D-1) (Avoid G V u) := by
    by_cases two : ∃y,c.Out y ∧ y≠x ∧ ¬Q y
    · obtain ⟨y,h,nx,p⟩ := two
      exact ⟨y,h,nx,fun z hz zx zy => tight _ (scarce y z h hz nx zx zy p)⟩
    obtain ⟨y,h,nx⟩ := has_extra xs (one_cover x) (by omega)
    exact ⟨y,h,nx,fun u hu ux _ => tight _ (Classical.byContradiction (fun t => two ⟨u,hu,ux,t⟩))⟩
  obtain ⟨v,hv,xv,yv⟩ := first_at (overlap (k:=1) vs (cap _ hx) (cap _ hy) (by omega)) (by omega)
  have pick : Picks D (NextSet (G:=G) c x) := by
    obtain ⟨f,mem,inj⟩ := many
    exact ⟨fun i => Hpos (J:=G) c (f i),fun _ h => ⟨_,mem _ h,rfl⟩,
      fun _ _ i j e => inj _ _ i j (H_injective (G:=G) (c:=c) (mem _ i).1 (mem _ j).1 e)⟩
  obtain ⟨_,⟨i,hi,rfl⟩,nv⟩ := has_extra pick (one_cover v) (by omega)
  obtain ⟨j,hj,ji⟩ := has_extra many (one_cover i) (by omega)
  let a := c.v (step m j)
  have ha : A a := ⟨j,hj,rfl⟩
  obtain ⟨b,hb,ba⟩ := has_extra R.size (one_cover a) (by omega)
  have aw := fixed_red hx stop hi (fixed _ hi) hj (Ne.symm ji)
  have hw := twin c stop hx hi
  by_cases exc : Q y
  · exact line_seed R large xs vs small bound cap hx hy (Ne.symm yx) rest ha hb (Ne.symm ba)
      (rich _ hx plain _ hb) hv hw (Ne.symm nv) xv yv (common_H hx no exc hi).2 aw
  exact line_seed R large xs vs small bound cap hy hx yx (fun _ h u t => rest _ h t u)
    ha hb (Ne.symm ba) (rich _ hy exc _ hb) hv hw (Ne.symm nv) yv xv (fixed_x hx hi (fixed _ hi)) aw

#print axioms Track.capped_peak
end WildCycles.Track
