import DisjointEndXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem lone_top (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=m+D)
    (length : m=3*D-1) (large : 4≤D)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (others : ∀y,c.Out y → y≠x → Covered (D-1) (Mask G c y)) :
    Has n (3*D-1) G.red := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have R := (regions_of c stop hx many).1
  have xs : Picks (D-1+1) c.Out := c.outsiders (by omega) (by omega)
  have inside : Picks m (InTour c) := ⟨c.v,fun i h => ⟨_,h,rfl⟩,c.simple⟩
  have ac : Covered D A := (top _ hx).map (fun i => c.v (step m i))
  have vs : Picks (2*D-1) V := drop_set inside ac (by omega)
  have cap : ∀u,c.Out u → Covered D (Avoid G V u) :=
    fun _ h => restrict_cov (missed h (top _ h)) (fun _ q => ⟨q.1.1,q.2⟩)
  have light : ∀u,c.Out u → u≠x → Covered (D-1) (Avoid G V u) :=
    fun _ h ne => restrict_cov (missed h (others _ h ne)) (fun _ q => ⟨q.1.1,q.2⟩)
  apply Classical.byContradiction;intro nr
  obtain ⟨y,v,hy,yx,hv,xv,yv⟩ := separate_start hx no width length large many (top _ hx) others nr
  obtain ⟨b,f,g,rf,rg,st,en,link⟩ := over_path xs vs cap light hx hy (Ne.symm yx) hv xv yv
    (by omega) (by omega)
  have hb : c.Out b := en ▸ rf.mem _ (by omega)
  have bx : b≠x := by
    intro e
    have := rf.inj (D-1) 0 (by omega) (by omega) (by rw [en,e,st])
    omega
  obtain ⟨a,ma,off⟩ := has_extra R.size (missed hb (others _ hb bx)) (by omega)
  have ba : G.red b a := Classical.byContradiction (fun h => off ⟨in_after ma,h⟩)
  obtain ⟨z,mz,za⟩ := has_extra R.size (one_cover a) (by omega)
  have xz : G.red x z := by
    obtain ⟨i,hi,rfl⟩ := mz
    exact G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1)) (no_next c stop hx hi)
  have body := weave (G:=G) f g (by omega) rf rg R.bx R.bv R.vx.flip link (by intro i h e;omega)
  rw [st,show D-1+1-1=D-1 by omega,en] at body
  have tail := block_walk (show RedBlock G A D from ⟨R.size,R.ba,(regions_of c stop hx many).2⟩)
    (by omega) ma mz (Ne.symm za)
  have walk := body.join tail (by rintro _ (q|q) t;exact R.ax _ t q;exact R.av _ t q) ba
  have res := walk.close (by omega) (G.rsymm _ _ xz)
  rw [show D-1+1+(D-1)+D=3*D-1 by omega] at res
  exact nr res
#print axioms Track.lone_top
end WildCycles.Track
