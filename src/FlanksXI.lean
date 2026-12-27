import CircuitXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem arm_small (R : Regions G A V X D) (large : 4 ≤ D) (trip : Picks 3 (fun a => A a ∧ V (mate a)))
    (miss : Covered D (Missing G A V x)) (b : Nat) :
    ∃ a z i, a≠b ∧ Arm G A V x a z i ∧ (z=a ∨ z=mate a) := by
  by_cases yes : ∃ a, A a ∧ a≠b ∧ G.red x a
  · obtain ⟨a,ha,ne,h⟩ := yes
    exact ⟨a,a,1,ne,⟨ha,h,.inl ⟨rfl,rfl⟩⟩,.inl rfl⟩
  have loss : Picks (D-1) (fun a => A a ∧ Missing G A V x a) := by
    apply picks_mono (drop_set (p:=D-1) R.size (one_cover b) (by omega)) (Nat.le_refl _)
    rintro a ⟨u,v⟩
    exact ⟨u,.inl u,fun e => yes ⟨a,u,v,e⟩⟩
  have cost := budget miss loss R.av
  obtain ⟨a,⟨ha,ma⟩,free⟩ := has_extra trip ((one_cover b).add (cost.map mate)) (by omega)
  have link : G.red x (mate a) := by
    apply Classical.byContradiction
    intro bad
    exact free (.inr ⟨mate a,⟨ma,.inr ma,bad⟩,mate_back a⟩)
  exact ⟨a,mate a,2,fun e => free (.inl e),⟨ha,link,.inr
    ⟨rfl,ma,(G.pair (R.ba _ ha) (R.bv _ ma) (has_mate a)).1⟩⟩,.inr rfl⟩

theorem choose_ends (R : Regions G A V X D) (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (miss : ∀u,X u → Covered D (Missing G A V u)) (large : 4≤D)
    (qx : ∀u,Q u → X u) (pc : Picks q Q) (hq : 1≤q) (full : q=1 → Covered q Q)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u) :
    ∃f,Row Q q f ∧ Anchors G A V (f 0) (f (q-1)) := by
  by_cases trip : Picks 3 (fun a => A a ∧ V (mate a))
  · obtain ⟨f,mem,inj⟩ := pc
    have hu := qx _ (mem _ hq)
    have hv := qx _ (mem (q-1) (by omega))
    obtain ⟨a,z,i,_,ha,hz⟩ := arm_small R large trip (miss _ hu) n
    obtain ⟨b,w,j,ne,hb,hw⟩ := arm_small R large trip (miss _ hv) a
    refine ⟨f,⟨mem,inj⟩,a,b,z,w,i,j,ne.symm,?_,ha,hb⟩
    intro e
    rcases hz with h|h <;> rcases hw with g|g
    · exact ne (g.symm.trans (e.symm.trans h))
    · exact only _ _ hb.1 ha.1 ne ((g.symm.trans (e.symm.trans h)) ▸
        (G.pair (R.ba _ hb.1) (by rw [←g,←e,h];exact R.ba _ ha.1) (has_mate b)).2)
    · exact only _ _ ha.1 hb.1 ne.symm ((h.symm.trans (e.trans g)) ▸
        (G.pair (R.ba _ ha.1) (by rw [←h,e,g];exact R.ba _ hb.1) (has_mate a)).2)
    · exact ne (mate_inj (g.symm.trans (e.symm.trans h)))
  have cv := (pick_or_cover 2 (fun a => A a ∧ V (mate a))).resolve_left trip
  obtain ⟨a,b,ha,hb,ne⟩ := two_points (drop_set (p:=2) R.size cv (by omega)) (by omega)
  obtain ⟨u,au⟩ := off _ ha.1 (fun t => ha.2 ⟨ha.1,t⟩)
  obtain ⟨v,bv⟩ := off _ hb.1 (fun t => hb.2 ⟨hb.1,t⟩)
  have diff : mate a≠mate b := fun h => ne (mate_inj h)
  have big : 2≤q := by
    by_cases small : q=1
    · exact two_roots ⟨pc,full small⟩ u v diff
    omega
  obtain ⟨f,row,x,y⟩ := ends_row pc big u v diff
  refine ⟨f,row,?_⟩
  rw [x,y]
  exact ⟨a,b,a,b,1,1,ne,ne,⟨ha.1,au,.inl ⟨rfl,rfl⟩⟩,hb.1,bv,.inl ⟨rfl,rfl⟩⟩

theorem partitioned (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (xc : Picks k X) (miss : ∀u,X u → Covered D (Missing G A V u))
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (lim : k≤D) (large : 5≤D)
    (g3 : 3≤r ∨ (r=2 ∧ k+3≤w+r)) (gk : r≤k) (surplus : r<k → k+1≤w+r ∨ DistanceBand G V X D w k r)
    (thin : r=2 → Covered (k-1) Q)
    (qx : ∀u,Q u → X u) (some : ∃u,Q u)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u)
    (rich : ∀x,X x → ¬Q x → ∀v,A v → G.red x v)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y) : Has n (D+(2*k-r)) G.red := by
  let P := fun u => X u ∧ ¬Q u
  let h := (2*k-r)/2+1
  obtain ⟨q,le,pc,cap⟩ := upto Q h
  have small : q<k := by
    rcases g3 with ge|eq
    · unfold h at le;omega
    have := count_le pc (thin eq.1);omega
  have big : k+q≤2*k-r → q≠h := by unfold h;omega
  have limq : 2*q≤2*k-r+2 := by unfold h at le;omega
  have full : q=1 → Covered q Q := fun v => cap.resolve_left (by unfold h;omega)
  have pos : 1≤q := by
    by_cases lo : q=0
    · obtain ⟨v,hv⟩ := some
      obtain ⟨_,u⟩ := cap.resolve_left (by unfold h;omega)
      obtain ⟨i,hi,_⟩ := u _ hv;omega
    omega
  obtain ⟨f,row,ends⟩ := choose_ends R only miss (by omega) qx pc pos full off
  have cost : k+q≤2*k-r → Covered q (fun u => A u ∧ ¬V (mate u)) := by
    intro top
    apply restrict_cov ((cap.resolve_left (big top)).map mate)
    exact fun u t => ⟨mate u,(off u t.1 t.2).1,mate_back _⟩
  have stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v) := by
    intro x h
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩


  have avail : Picks (min (k-q) (2*k-r+1-2*q)) P := by
    rcases cap with done|cv
    · unfold h at done;exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
    exact drop_set xc cv (by omega)
  have alt : k+q≤2*k-r → k+1≤w+r ∨ SecondWay G A P V X D w k r := by
    intro top
    rcases surplus (by omega) with done|other
    · exact .inl done
    refine .inr ⟨other,?_⟩
    intro a ha
    rintro (v|v)
    · exact only _ _ ha v (has_mate _).2 (G.pair (R.ba _ ha) (R.ba _ v) (has_mate _)).2
    exact v.2 (off a ha (fun h => R.vx _ h v.1)).1
  exact circuit R ac vc cost avail (fun _ z => z.1) qx (fun _ t p => t.2 p)
    (fun _ h => rich _ h.1 h.2) stock lim (by omega) pos limq small g3 gk alt row poor ends

theorem broad (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (size : m+k≤n) (lim : k≤D) (large : 5≤D)
    (g3 : 3≤r ∨ (r=2 ∧ 2*D+k+3≤m+r ∧ n=m+k)) (gk : r≤k) (surplus : r<k → 2*D+k+1≤m+r ∨ (∃U, k+U=m-2*D+2*r ∧ 6≤U ∧ U≤r ∧ n≤m+k+1 ∧ n+6≤m+k+U ∧ k+r≤D+2*U+2)) (half : 2*D≤m) :
    Has n (D+(2*k-r)) G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  let w := m-2*D
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have miss : ∀u,c.Out u → Covered D (Missing G A V u) := by
    intro u hu;apply restrict_cov (missed hu (top _ hu))
    exact fun _ t => ⟨t.1.elim in_after (fun l => l.1),t.2⟩
  have ac : Count D A := ⟨R.size,(top _ hx).map (fun i => c.v (step m i))⟩
  have vc : Count (D+w) V := by
    have ring : Count (D+(D+w)) (InTour c) := by
      rw [show D+(D+w)=m by clear surplus; unfold w;omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
  have xc := c.outsiders (k:=k) (by omega) size
  have off : ∀a,A a → ¬V (mate a) → Q (mate a) ∧ G.red (mate a) a := by
    intro a ha gone
    have z : mate a<n := by obtain ⟨i,h,rfl⟩ := in_after ha;exact H i h
    have edge := G.pair (R.ba _ ha) z (has_mate _)
    have old : ¬A (mate a) := fun h => only _ _ ha h (has_mate _).2 edge.2
    have out : c.Out (mate a) := ⟨z,fun i hi e => gone ⟨⟨i,hi,e.symm⟩,old⟩⟩
    obtain ⟨i,hi,eq⟩ := ha
    exact ⟨⟨out,i,hi,by rw [eq];exact G.bsymm _ _ edge.2⟩,G.rsymm _ _ edge.1⟩
  have rich : ∀y,c.Out y → ¬Q y → ∀a,A a → G.red y a := by
    rintro y hy ok _ ⟨i,hi,rfl⟩
    exact G.otherwise hy.1 (c.bound _ (step_lt hi.1)) (hy.2 _ (step_lt hi.1))
      (fun b => ok ⟨hy,i,hi,b⟩)
  have cond : 3≤r ∨ (r=2 ∧ k+3≤w+r) := by clear surplus; unfold w;omega
  have region : r<k → k+1≤w+r ∨ DistanceBand G V c.Out D w k r := by
    intro h
    rcases surplus h with good|⟨U,scale,six,rr,size,pay,sl⟩
    · exact .inl (by unfold w;omega)
    exact .inr ⟨m,U,c,rfl,fun _ e => e.1,no,scale,six,rr,size,pay,by unfold w;omega,sl⟩
  have thin : r=2 → Covered (k-1) Q := by
    intro eq
    apply restrict_cov ((c.outside_cover (k:=k) (by clear surplus;omega)).erase hx)
    rintro y ⟨oy,i,hi,b⟩
    exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
  by_cases some : ∃u,Q u
  · apply partitioned R ac vc xc miss only lim large cond gk region thin
      (fun _ h => h.1) some off rich
    intro y z hy hz _
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro i hi
      have l := common_H hx no hy (mem i hi)
      exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
    intro i j hi hj e
    exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
  apply partitioned (Q:=fun y => y=x) R ac vc xc miss only lim large cond gk
    region (fun _ => ⟨fun _ => x,by rintro _ rfl;exact ⟨0,by omega,rfl⟩⟩) (by rintro _ rfl;exact hx) ⟨x,rfl⟩
  · exact fun a h u => False.elim (some ⟨_,(off _ h u).1⟩)
  · exact fun y h _ => rich y h (fun t => some ⟨_,t⟩)
  rintro _ _ rfl rfl ne;exact False.elim (ne rfl)

theorem longer (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (size : m+k≤n) (lim : k≤D) (large : 5≤D)
    (g3 : 3≤r ∨ (r=2 ∧ 2*D+k+3≤m+r ∧ n=m+k)) (gk : r≤k) (surplus : r<k → 2*D+k+1≤m+r) (half : 2*D≤m) :
    Has n (D+(2*k-r)) G.red :=
  broad H hx no many top size lim large g3 gk (fun h => .inl (surplus h)) half

#print axioms Track.broad

theorem long_ring (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (size : m+k≤n) (lim : k≤D) (large : 5≤D)
    (g3 : 3≤r) (gk : r≤k) (surplus : r<k → 2*D+k+1≤m+r) (half : 2*D≤m) :
    Has n (D+(2*k-r)) G.red := by
  exact longer H hx no many top size lim large (.inl g3) gk surplus half

#print axioms Track.longer
#print axioms Track.long_ring
end WildCycles.Track
