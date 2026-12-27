import FirstHeavyXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem two_cliques (R : Regions G A V X D) (large : 4≤D) (xs : Picks D X) (_hx : X x)
    (block : RedBlock G T (D-1)) (sub : ∀u,T u → V u)
    (all : ∀u,X u → ∀v,A v → G.red u v)
    (others : ∀u,X u → u≠x → ∀v,T v → G.red u v) : Has n (3*D-1) G.red := by
  obtain ⟨y,z,⟨hy,yx⟩,⟨hz,zx⟩,yz⟩ :=
    two_points (drop_set (p:=2) xs (one_cover x) (by omega)) (by decide)
  obtain ⟨a,b,ha,hb,ab⟩ := two_points block.1 (by omega)
  let Y := fun v => X v ∧ ¬(v=y ∨ v=z)
  obtain ⟨g,good,inj⟩ := drop_set (p:=D-2) xs ((one_cover y).add (one_cover z)) (by omega)
  obtain ⟨f,mem,fi⟩ := R.size
  have main := weave (G:=G) f g (by omega : D-2<D) (show Row A D f from ⟨mem,fi⟩)
    (show Row Y (D-2) g from ⟨good,inj⟩) R.ba (fun _ h => R.bx _ h.1)
    (fun _ p t => R.ax _ p t.1)
    (fun i h => ⟨G.rsymm _ _ (all _ (good _ h).1 _ (mem _ (by omega))),
      all _ (good _ h).1 _ (mem (i+1) (by omega))⟩)
    (fun i _ h => R.red _ _ (mem _ (by omega)) (mem _ h)
      (fun e => by have := fi i (i+1) (by omega) h e;omega))
  have start := Arc.one (G:=G) (P:=fun u => u=y) (R.bx _ hy) rfl
  have term := Arc.one (G:=G) (P:=fun u => u=z) (R.bx _ hz) rfl
  have right := start.join (block_walk block (by omega) ha hb ab)
    (by rintro _ rfl h;exact R.vx _ (sub _ h) hy) (others _ hy yx _ ha)
  have tail := right.join term (by
    rintro _ (q|t) rfl
    · exact yz q.symm
    exact R.vx _ (sub _ t) hz) (G.rsymm _ _ (others _ hz zx _ hb))
  have dis : Sep (fun v => A v ∨ Y v) (fun v => (v=y ∨ T v) ∨ v=z) := by
    rintro _ (e|e) ((rfl|t)|rfl)
    · exact R.ax _ e hy
    · exact R.av _ e (sub _ t)
    · exact R.ax _ e hz
    · exact e.2 (.inl rfl)
    · exact R.vx _ (sub _ t) e.1
    exact e.2 (.inr rfl)
  have path := main.join tail dis (G.rsymm _ _ (all _ hy _ (mem _ (by omega))))
  have res := path.close (by omega) (all _ hz _ (mem _ (by omega)))
  rwa [show D+(D-2)+(1+(D-1)+1)=3*D-1 by omega] at res

theorem separate_start (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=m+D)
    (length : m=3*D-1) (large : 4≤D)
    (many : Picks D (Mask G c x)) (top : Covered D (Mask G c x))
    (others : ∀y,c.Out y → y≠x → Covered (D-1) (Mask G c y))
    (nr : ¬Has n (3*D-1) G.red) :
    ∃y v,c.Out y ∧ y≠x ∧ Rest c (After G c x) v ∧ G.red x v ∧ G.red y v := by
  let A := After G c x
  let V := Rest c A
  let S := Spoke G c x
  let T := fun v => V v ∧ ¬S v
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have R := (regions_of c stop hx many).1
  have xs : Picks D c.Out := c.outsiders (by omega) (by omega)
  have all : Picks m (InTour c) := ⟨c.v,fun i h => ⟨_,h,rfl⟩,c.simple⟩
  have ac : Covered D A := top.map (fun i => c.v (step m i))
  have vs : Picks (2*D-1) V := drop_set all ac (by omega)
  have ts : Picks (D-1) T := drop_set vs (spokes_cov c top) (by omega)
  apply Classical.byContradiction;intro split
  have uniform : ∀y,c.Out y → y≠x → ∀v,T v → Spoke G c y v := by
    intro y hy ne v t
    have r := G.otherwise hx.1 t.1.1.bd (hx.ne t.1.1) (fun h => t.2 ⟨t.1.1,h⟩)
    exact ⟨t.1.1,(G.cover _ _ hy.1 t.1.1.bd (hy.ne t.1.1)).resolve_left
      (fun e => split ⟨_,_,hy,ne,t.1,r,e⟩)⟩
  have avoid : ∀y,c.Out y → y≠x → ∀v,InTour c v → ¬T v → G.red y v := by
    intro y hy ne v hv bad
    exact G.otherwise hy.1 hv.bd (hy.ne hv)
      (fun h => bad (all_if_full ts (uniform y hy ne) (spokes_cov c (others _ hy ne)) ⟨hv,h⟩))
  obtain ⟨u,hu,ux⟩ := has_extra xs (one_cover x) (by omega)
  have pm : Picks (D-1) (Mask G c u) :=
    picks_mono (on_positions (c:=c) (fun _ h => h.1.1) ts) (Nat.le_refl _)
      (fun _ h => ⟨h.1,(uniform _ hu ux _ h.2).2⟩)
  obtain ⟨R',only⟩ := regions_of c stop hu pm
  have sub : ∀v,After G c u v → V v ∧ ¬T v := by
    rintro _ ⟨i,hi,rfl⟩
    have t : T (c.v i) := all_if_full ts (uniform _ hu ux) (spokes_cov c (others _ hu ux)) ⟨⟨_,hi.1,rfl⟩,hi.2⟩
    refine ⟨⟨⟨_,step_lt hi.1,rfl⟩,?_⟩,fun h => no_next c stop hu hi (uniform _ hu ux _ h).2⟩
    rintro ⟨l,hl,e⟩
    have eq := step_inj hl.1 hi.1 (c.simple _ _ (step_lt hl.1) (step_lt hi.1) e)
    subst l;exact t.2 ⟨⟨_,hi.1,rfl⟩,hl.2⟩
  apply nr
  apply two_cliques R large xs hx (show RedBlock G (After G c u) (D-1) from ⟨R'.size,R'.ba,only⟩)
    (fun _ h => (sub _ h).1)
  · intro y hy v hv
    by_cases ne : y=x
    · subst y;obtain ⟨i,hi,rfl⟩ := hv
      exact G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1)) (no_next c stop hx hi)
    exact avoid _ hy ne _ (in_after hv) (fun h => h.1.2 hv)
  exact fun _ h q _ t => avoid _ h q _ (in_after t) (sub _ t).2
#print axioms Track.separate_start
end WildCycles.Track
