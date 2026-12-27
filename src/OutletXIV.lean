import RayReturnXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem tiny_chain (R : Regions G A V X D) (xc : Picks k X)
    (hk : 4≤k) (lim : 0<D)
    (rich : ∀u,X u → ∀v,A v → G.red u v)
    (common : ∀x y,X x → X y → Common G V (k-1) x y) :
    Has n (D+(2*k-1)) G.red := by
  obtain ⟨f,mem,inj⟩ := xc
  have row : Row X k f := ⟨mem,inj⟩
  let T := fun i v => V v ∧ G.red (f i) v ∧ G.red (f (i+1)) v
  obtain ⟨g,rg,ok⟩ := finish_gaps (k:=k-1) T (fun _ => False) id
    (by intro i h bad;contradiction) (by intro i j hi hj bad;contradiction)
    (fun i h _ => common _ _ (mem i (by omega)) (mem (i+1) (by omega)))
  have body := weave (G:=G) f g (by omega : k-1<k) row
    (show Row V (k-1) g from ⟨fun _ h => (ok _ h).1,rg.inj⟩)
    R.bx R.bv (fun _ h t => R.vx _ t h)
    (fun _ h => ⟨(ok _ h).2.1,G.rsymm _ _ (ok _ h).2.2⟩) (by intro i h t;omega)
  obtain ⟨a,ma,ia⟩ := R.size
  have ra : Row A D a := ⟨ma,ia⟩
  have back := weave (G:=G) a id (by omega : 0<D) ra
    (show Row (fun _ => False) 0 id from ⟨by intro i hi;omega,by intro i hi;omega⟩)
    R.ba (by intro _ f;contradiction) (by intro _ _ f;contradiction)
    (by intro i hi;omega)
    (fun i _ h => R.red _ _ (ma _ (by omega)) (ma _ h)
      (by intro e;have := ia i (i+1) (by omega) h e;omega))
  have dis : Sep (fun v => X v ∨ V v) (fun v => A v ∨ False) := by
    rintro _ (h|h) (t|t) <;> first | contradiction | exact R.ax _ t h | exact R.av _ t h
  have finish := (body.join back dis (rich _ (mem _ (by omega)) _ (ma _ (by omega)))).close
    (by omega) (G.rsymm _ _ (rich _ (mem _ (by omega)) _ (ma _ (by omega))))
  rwa [show k+(k-1)+(D+0)=D+(2*k-1) by omega] at finish

def Outlet (G : Game n) (c : Tour n m G.blue) (x : Nat) :=
   ∃y i,c.Out y ∧ Mask G c y i ∧ ¬G.blue x (c.v i) ∧
        (After G c x (c.v i) ∨ ¬G.red y (c.v i))

theorem outlet_lemma (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (many : Picks D (Mask G c x))
    (top : Covered D (Mask G c x)) (paired : PairedRing (G:=G) c)
    (size : n=m+k) (len : m=2*D+w) (ratio : k=2*r+w+u)
    (hk : 4≤k) (unit : u≤1) (room : 2*r+u<D)
    (height : m+3*r≤3*D+2) (pay : (n+1)/2+r≤D+k)
    (pos : 1≤r+u) (nr : ¬ Has n (D+k+w+r) G.red) : Outlet G c x := by
  apply Classical.byContradiction;intro fail
  let A := After G c x
  let V := Rest c A
  let S := fun v => InTour c v ∧ G.blue x v
  let W := fun v => V v ∧ ¬S v
  have stop : Stuck G c := fun ⟨r,_⟩ => no ⟨r⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have sv : ∀v,S v → V v := by
    intro v h;refine ⟨h.1,?_⟩
    rintro ⟨i,hi,rfl⟩;exact no_next c stop hx hi h.2
  have ac : Count D A := ⟨R.size,top.map (fun i => c.v (step m i))⟩
  have vc : Count (D+w) V := by
    have ring : Count (D+(D+w)) (InTour c) := by
      rw [show D+(D+w)=m by omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
  have sc : Count D S := by
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨⟨fun i => c.v (f i),fun _ h => ⟨⟨_,(mem _ h).1,rfl⟩,(mem _ h).2⟩,?_⟩,?_⟩
    · exact fun i j hi hj e => inj _ _ hi hj (c.simple _ _ (mem _ hi).1 (mem _ hj).1 e)
    apply restrict_cov (top.map c.v)
    rintro v ⟨⟨i,hi,rfl⟩,b⟩
    exact ⟨i,⟨hi,b⟩,rfl⟩
  have wc : Count w W := vc.split sc sv
  have xc : Picks k c.Out := c.outsiders (by omega) (by omega)
  have avoid : ∀u,c.Out u → ∀a,A a → ¬G.blue u a := by
    intro u hu a ha b
    obtain ⟨i,hi,e⟩ := in_after ha
    subst a;exact fail ⟨u,i,hu,⟨hi,b⟩,fun h => R.av _ ha (sv _ ⟨⟨i,hi,rfl⟩,h⟩),.inl ha⟩
  have rich : ∀u,c.Out u → ∀a,A a → G.red u a :=
    fun u hu a ha => G.otherwise hu.1 (R.ba _ ha) (R.ax.ne ha hu).symm (avoid _ hu _ ha)
  have all : ∀u,c.Out u → ∀v,W v → G.red u v := by
    intro u hu v h
    obtain ⟨i,hi,e⟩ := h.1.1
    subst v
    apply Classical.byContradiction;intro bad
    have blue := (G.cover _ _ hu.1 (c.bound _ hi) (hu.2 _ hi)).resolve_left bad
    exact fail ⟨u,i,hu,⟨hi,blue⟩,fun p => h.2 ⟨⟨_,hi,rfl⟩,p⟩,.inr bad⟩
  have bd : ∀v,InTour c v → mate v<n := by
    rintro _ ⟨i,hi,rfl⟩;exact paired i hi
  have iso : ∀a,A a → V (mate a) := by
    intro a ha
    have sm := bd _ (in_after ha)
    have edge := (G.pair (R.ba _ ha) sm (has_mate _)).2
    refine ⟨?_,fun h => only _ _ ha h (has_mate _).2 edge⟩
    apply Classical.byContradiction;intro bad
    exact avoid _ ⟨sm,fun i hi e => bad ⟨i,hi,e.symm⟩⟩ _ ha (G.bsymm _ _ edge)
  have off : ∀v,V v → ¬V (mate v) → A (mate v) ∨ c.Out (mate v) := by
    intro v h bad;by_cases a : A (mate v)
    · exact .inl a
    exact .inr ⟨bd _ h.1,fun i hi e => bad ⟨⟨i,hi,e.symm⟩,a⟩⟩
  apply nr
  by_cases small : r=0
  · rw [show D+k+w+r=D+(2*k-1) by omega]
    apply tiny_chain R xc hk (by omega) rich
    intro x y hx hy
    exact picks_mono wc.1 (by omega) (fun _ h => ⟨h.1,all _ hx _ h,all _ hy _ h⟩)
  have pairs := close_count (j:=3*r-2) hx no many top (by omega)
  obtain ⟨f,H,_⟩ := gap_choice_aux (r:=r) (fun _ t => t) pairs (by omega)
  obtain ⟨p,v,q,Z⟩ := packed_rays H R sv off no xc iso pay
  have trans : Rays G A V c.Out r p v q :=
    ⟨⟨fun _ h => sv _ (Z.pool.mem _ h),Z.pool.inj⟩,Z.ends,Z.sep⟩
  obtain ⟨a,b,_,hb,ok,path⟩ := ray_return R xc wc.1 (fun _ h => h.1) rich all trans
    (fun _ hi h => h.2 (Z.pool.mem _ hi)) ratio room
  have e := ok (by omega)
  exact path.close (by omega) (R.red _ _ hb e.1 (Ne.symm e.2))

#check outlet_lemma
#print axioms Track.outlet_lemma
end WildCycles.Track
