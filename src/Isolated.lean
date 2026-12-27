import NextWalks
import SaturatedX
import Turn

set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Degree
variable {n m x y z : Nat} {G : Game n} {c : Tour n m G.blue}
variable {f : Nat → Nat} {U : Nat → Prop}

/-- At least three red neighbors remain in U. When two outside
vertices have disjoint red neighborhoods there, these three neighbors
already fill the other vertex's entire blue budget. -/
private theorem full_split (stock : Picks 6 U) (sub : ∀v,U v → InTour c v)
    (top : ∀u,c.Out u → Covered 3 (Mask G c u))
    (hx : c.Out x) (hz : c.Out z)
    (apart : ∀v,U v → G.red z v → ¬G.red x v) :
    Picks 3 (fun v => U v ∧ G.red z v) ∧
    ∀v,Spoke G c x v → U v ∧ G.red z v := by
  have good : Picks 3 (fun v => U v ∧ G.red z v) := by
    apply picks_mono (drop_set (p:=3) stock (spokes_cov c (top _ hz)) (by decide)) (by decide)
    rintro v ⟨hv,off⟩
    have r := sub _ hv
    exact ⟨hv,G.otherwise hz.1 r.bd (hz.ne r) (fun b => off ⟨r,b⟩)⟩
  refine ⟨good,fun _ h => all_if_full good ?_ (spokes_cov c (top _ hx)) h⟩
  rintro v ⟨hv,red⟩
  have r := sub _ hv
  exact ⟨r,(G.cover _ _ hx.1 r.bd (hx.ne r)).resolve_left (apart _ hv red)⟩

/-- If z shares no available red connector with either x or y after
reserving a four-vertex red path, the wild mate of a common neighbor
of x,y supplies the missing edge. -/
theorem split_finish (sz : n=m+3) (len : 10≤m) (H : PairedRing (G:=G) c)
    (top : ∀u,c.Out u → Covered 3 (Mask G c u))
    (hx : c.Out x) (hy : c.Out y) (hz : c.Out z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (row : Row (InTour c) 4 f) (link : ∀i,i+1<4 → G.red (f i) (f (i+1)))
    (apart : ∀v,InTour c v → ¬ Used f 4 v → G.red z v → ¬G.red x v ∧ ¬G.red y v) :
    Has n 9 G.red := by
  let V := fun v => InTour c v ∧ ¬Used f 4 v
  have stock : Picks 6 V := drop_set (show Picks m (InTour c) from
    ⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩) (used_cov f 4) (by omega)
  have sub : ∀v,V v → InTour c v := fun _ h => h.1
  have sep := fun v (h : V v) => apart v h.1 h.2
  obtain ⟨_,bx⟩ := full_split stock sub top hx hz (fun v h e => (sep v h e).1)
  obtain ⟨_,byy⟩ := full_split stock sub top hy hz (fun v h e => (sep v h e).2)
  obtain ⟨red,bz⟩ := full_split stock sub top hz hx (fun v h e l => (sep v h l).1 e)
  have covered : ∀v,InTour c v → G.red y v ∨ G.red z v := by
    intro v hv
    exact (G.cover _ _ hy.1 hv.bd (hy.ne hv)).imp_right (fun b => (byy _ ⟨hv,b⟩).2)
  have common : Common G V 3 x y := by
    refine picks_mono red (by decide) ?_
    rintro v ⟨h,r⟩
    exact ⟨h,r,(covered _ h.1).resolve_right (fun e => (sep v h e).1 r)⟩
  have blue : ∀u,c.Out u → ∀v,Spoke G c u v → V v ∧ ¬G.red u v := by
    intro u hu v h
    rcases (c.outside_cover (k:=3) (by omega)).exhaust3 hx hy hz xy yz xz hu with rfl|rfl|rfl
    · obtain ⟨p,e⟩ := bx v h;exact ⟨p,(sep _ p e).1⟩
    · obtain ⟨p,e⟩ := byy v h;exact ⟨p,(sep _ p e).2⟩
    · obtain ⟨p,e⟩ := bz v h;exact ⟨p,fun l => (sep _ p l).1 e⟩
  have path : ∀u,c.Out u → ∀i,i<4 → G.red u (f i) := by
    intro u hu i hi
    have h := row.mem i hi
    exact G.otherwise hu.1 h.bd (hu.ne h) (fun b => (blue _ hu _ ⟨h,b⟩).1.2 ⟨i,hi,rfl⟩)
  -- Three choices of q let us keep its mate off the two middle vertices of the path.
  obtain ⟨q,⟨hq,xq,_⟩,off⟩ := has_extra common
    ((one_cover (mate (f 1))).add (one_cover (mate (f 2)))) (by decide)
  obtain ⟨r,⟨hr,xr,yr⟩,free⟩ := has_extra common
    ((one_cover q).add (one_cover (mate q))) (by decide)
  have mq : mate q<n := by
    obtain ⟨i,h,e⟩ := hq.1
    rw [←e];exact H i h
  have wild := G.pair hq.1.bd mq (has_mate q)
  have hm : InTour c (mate q) := by
    apply Classical.byContradiction
    intro out
    have u : c.Out (mate q) := ⟨mq,fun i h e => out ⟨i,h,e.symm⟩⟩
    exact (blue _ u q ⟨hq.1,G.bsymm _ _ wild.2⟩).2 (G.rsymm _ _ wild.1)
  have qm := (has_mate q).2
  have qr : q≠r := fun e => free (.inl e.symm)
  have mr : mate q≠r := fun e => free (.inr e.symm)
  have mb : mate q≠f 1 := fun e => off (.inl (by rw [←e,mate_back]))
  have mc : mate q≠f 2 := fun e => off (.inr (by rw [←e,mate_back]))
  have pi : ∀i j,i<j → j<4 → f i≠f j := fun i j l h e =>
    Nat.ne_of_lt l (row.inj _ _ (by omega) h e)
  have qa := fun i (h : i<4) (e : q=f i) => hq.2 ⟨i,h,e.symm⟩
  have ra := fun i (h : i<4) (e : r=f i) => hr.2 ⟨i,h,e.symm⟩
  -- If the mate is red-adjacent to z, leave it off a three-vertex
  -- subpath of f. This works even if the mate is an endpoint of f.
  by_cases mz : G.red z (mate q)
  · obtain ⟨i,hi,clean⟩ : ∃i,i≤1 ∧ mate q≠f i ∧ mate q≠f (i+1) ∧ mate q≠f (i+2) := by
      by_cases ma : mate q=f 0
      · exact ⟨1,by decide,mb,mc,by rw [ma];exact pi 0 3 (by decide) (by decide)⟩
      exact ⟨0,by decide,ma,mb,mc⟩
    obtain ⟨m0,m1,m2⟩ := clean
    have h0 : i<4 := by omega
    have h1 : i+1<4 := by omega
    have h2 : i+2<4 := by omega
    have a := row.mem i h0
    have b := row.mem (i+1) h1
    have d := row.mem (i+2) h2
    exact Next.walk9 x q (mate q) z (f i) (f (i+1)) (f (i+2)) y r
      ⟨hx.1,hq.1.bd,mq,hz.1,a.bd,b.bd,d.bd,hy.1,hr.1.bd⟩
      ⟨hx.ne hq.1,hx.ne hm,xz,hx.ne a,hx.ne b,hx.ne d,xy,hx.ne hr.1,
       qm,(hz.ne hq.1).symm,qa _ h0,qa _ h1,qa _ h2,(hy.ne hq.1).symm,qr,
       (hz.ne hm).symm,m0,m1,m2,(hy.ne hm).symm,mr,
       hz.ne a,hz.ne b,hz.ne d,yz.symm,hz.ne hr.1,
       pi _ _ (by omega) h1,pi _ _ (by omega) h2,(hy.ne a).symm,Ne.symm (ra _ h0),
       pi _ _ (by omega) h2,(hy.ne b).symm,Ne.symm (ra _ h1),
       (hy.ne d).symm,Ne.symm (ra _ h2),hy.ne hr.1⟩
      ⟨xq,wild.1,G.rsymm _ _ mz,path _ hz _ h0,link _ h1,link _ h2,
       G.rsymm _ _ (path _ hy _ h2),yr,G.rsymm _ _ xr⟩
  -- Otherwise the mate is outside the path and red-adjacent to y.
  -- Split f at its middle edge and use both halves.
  have my := (covered _ hm).resolve_right mz
  have clearM : ∀i,i<4 → mate q≠f i := fun i h e => mz (e.symm ▸ path _ hz _ h)
  have a := row.mem 0 (by decide)
  have b := row.mem 1 (by decide)
  have d := row.mem 2 (by decide)
  have e := row.mem 3 (by decide)
  exact Next.walk9 x q (mate q) y (f 0) (f 1) z (f 2) (f 3)
    ⟨hx.1,hq.1.bd,mq,hy.1,a.bd,b.bd,hz.1,d.bd,e.bd⟩
    ⟨hx.ne hq.1,hx.ne hm,xy,hx.ne a,hx.ne b,xz,hx.ne d,hx.ne e,
     qm,(hy.ne hq.1).symm,qa _ (by decide),qa _ (by decide),(hz.ne hq.1).symm,
     qa _ (by decide),qa _ (by decide),
     (hy.ne hm).symm,clearM _ (by decide),mb,(hz.ne hm).symm,mc,clearM _ (by decide),
     hy.ne a,hy.ne b,yz,hy.ne d,hy.ne e,
     pi _ _ (by decide) (by decide),(hz.ne a).symm,
     pi _ _ (by decide) (by decide),pi _ _ (by decide) (by decide),
     (hz.ne b).symm,pi _ _ (by decide) (by decide),pi _ _ (by decide) (by decide),
     hz.ne d,hz.ne e,pi _ _ (by decide) (by decide)⟩
    ⟨xq,wild.1,G.rsymm _ _ my,path _ hy _ (by decide),link 0 (by decide),
     G.rsymm _ _ (path _ hz _ (by decide)),path _ hz _ (by decide),link 2 (by decide),
     G.rsymm _ _ (path _ hx _ (by decide))⟩

end WildCycles.Track
