import EndAugmentXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

variable {M : Nat}

theorem one_end (size : Picks M U) (cap : ∀u,X u → Covered r (Avoid G U u))
    (pair : 2*r+1 ≤ M) (long : r+k ≤ M) (stock : Picks (k+1) X)
    (hk : 1 ≤ k) (hx : X x) (hy : X y) (xy : x≠y)
    (endok : G.red y z)
    (spare : ∀u,X u → ¬G.red u z → ∃d,Covered d (Avoid G U u) ∧ r+d+2≤M) :
    ∃b,G.red b z ∧ AP G X U k x b := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=0
    · subst k
      obtain ⟨v,hv,xv,yv⟩ := first_at (overlap size (cap _ hx) (cap _ hy) pair) (by omega)
      refine ⟨y,endok,?_⟩
      refine ⟨fun t => if t=0 then x else y,fun _ => v,⟨?_,?_⟩,
        ⟨fun _ _ => hv,by intro i j hi hj _;omega⟩,rfl,rfl,?_⟩
      · intro t h;split <;> assumption
      · intro t u ht hu eq;split at eq <;> split at eq <;>
          first | omega | exact False.elim (xy eq) | exact False.elim (xy eq.symm)
      · intro i hi;rw [show i=0 by omega];exact ⟨xv,G.rsymm _ _ yv⟩
    obtain ⟨b,good,f,g,rf,rg,fx,fy,edges⟩ := ih (by omega)
      (picks_mono stock (by omega) (fun _ h => h)) (by omega)
    obtain ⟨a,ha,free⟩ := has_extra stock (used_cov f (k+1)) (by omega)
    rw [←fx]
    rw [←fy] at good
    by_cases yes : G.red a z
    · rcases loose_augment rf rg edges ha free size cap pair (by omega) with done|openEnd
      · exact ⟨_,good,done⟩
      exact ⟨_,yes,openEnd⟩
    obtain ⟨d,hh,le⟩ := spare _ ha yes
    exact ⟨_,good,strict_augment rf rg edges ha free size cap hh le (by omega) (by omega)⟩

theorem tight_close (c : Tour n m G.blue) (hx : c.Out x) (hy : c.Out y) (xy : x≠y)
    (out : m+k≤n) (hk : 2≤k)
    (bnd : ∀u,c.Out u → Covered D (Mask G c u))
    (wide : 2*D+d+2≤m) (long : D+k+d≤m)
    (path : Arc G (InTour c) (d+1) a b) (ya : G.red y a) (bx : G.red b x) :
    Has n (2*k+d) G.red := by
  obtain ⟨len,v,rv,bv,va,vb,links⟩ := path
  let W := Used v (d+1)
  have short : Arc G W (d+1) a b :=
    ⟨len,v,⟨fun i hi => ⟨_,hi,rfl⟩,rv.inj⟩,bv,va,vb,links⟩
  let U := fun t => InTour c t ∧ ¬W t
  have inside : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
  have size : Picks (m-(d+1)) U := drop_set inside (used_cov v (d+1)) (by omega)
  have cap : ∀u,c.Out u → Covered D (Avoid G U u) := by
    intro u hu
    apply restrict_cov ((bnd _ hu).map c.v)
    rintro z ⟨⟨⟨i,hi,rfl⟩,_⟩,h⟩
    exact ⟨i,⟨hi,(G.cover _ _ hu.1 (c.bound _ hi) (hu.2 _ hi)).resolve_left h⟩,rfl⟩
  have spare : ∀u,c.Out u → ¬G.red u a → ∃l,Covered l (Avoid G U u) ∧ D+l+2≤m-(d+1) := by
    intro u hu red
    have mem : W a := ⟨0,by omega,va⟩
    have cv := missed hu (bnd _ hu)
    have ha : Avoid G (InTour c) u a := ⟨by rw [←va];exact rv.mem 0 (by omega),red⟩
    have pos := count_le (picks_mono (Count.single a).1 (Nat.le_refl _) (by rintro _ rfl;exact ha)) cv
    refine ⟨D-1,restrict_cov (cv.erase ha) ?_,by omega⟩
    exact fun v t => ⟨⟨t.1.1,t.2⟩,fun e => t.1.2 (e.symm ▸ mem)⟩
  obtain ⟨y',ya',f,g,rf,rg,fx,fy,eq⟩ :=
    one_end (k:=k-1) size cap (by omega) (by omega)
      (c.outsiders (by omega) (by omega)) (by omega) hx hy xy ya spare
  have path' := weave f g (by omega) rf rg (fun _ h => h.1) (fun _ h => h.1.bd)
    (fun _ h q => h.ne q.1 rfl) eq (by intro i hi hj;omega)
  rw [fx,show k-1+1-1=k-1 by omega,fy] at path'
  have sep : Sep (fun t => c.Out t ∨ U t) W := by
    rintro t (h|h) g
    · obtain ⟨i,hi,rfl⟩ := g;exact h.ne (rv.mem i hi) rfl
    exact h.2 g
  have res := (path'.join short sep ya').close (by omega) bx
  rwa [show k-1+1+(k-1)+(d+1)=2*k+d by omega] at res

theorem tight_middle (c : Tour n m G.blue) (H : PairedRing (G:=G) c)
    (stop : Stuck G c) (hx : c.Out x) (out : m+k≤n)
    (hk : 2≤k) (hd : 1≤d) (big : d<D)
    (many : Picks D (Mask G c x)) (bnd : ∀u,c.Out u → Covered D (Mask G c u))
    (wide : 2*D+d+2≤m) (long : D+k+d≤m) : Has n (2*k+d) G.red := by
  obtain ⟨y,v,a,hy,xy,hv,ha,va,yv,ea⟩ := enter_gap c H stop hx (by omega) (by omega) many bnd
  obtain ⟨R,_⟩ := regions_of c stop hx many
  let P := fun u => After G c x u ∧ u≠v
  obtain ⟨f,mf,inj⟩ := drop_set (p:=d-1) R.size ((one_cover a).add (one_cover v)) (by omega)
  have row : Row P (d-1) f :=
    ⟨fun i hi => ⟨(mf _ hi).1,fun e => (mf _ hi).2 (.inr e)⟩,inj⟩
  let g := insertV f 0 a
  have rg : Row P d g := by
    have r := row.insertV (i:=0) (by omega) (a:=a) ⟨ha,va.symm⟩
      (by rintro ⟨i,hi,e⟩;exact (mf _ hi).2 (.inl e))
    rwa [show d-1+1=d by omega] at r
  have body : Arc G P d a (g (d-1)) := by
    refine ⟨hd,g,rg,fun i hi => R.ba _ (rg.mem _ hi).1,by simp [g,insertV],rfl,?_⟩
    intro i hi
    exact R.red _ _ (rg.mem _ (by omega)).1 (rg.mem _ hi).1 (fun e => by
      have := rg.inj i (i+1) (by omega) hi e;omega)
  have beginPath := Arc.one (G:=G) (P:=fun u => u=v) hv.bd rfl
  have arc := beginPath.join body (by rintro _ rfl h;exact h.2 rfl) ea
  rw [Nat.add_comm] at arc
  have last : G.red (g (d-1)) x := by
    obtain ⟨i,h,e⟩ := (rg.mem (d-1) (by omega)).1
    rw [←e]
    exact G.rsymm _ _ (G.otherwise hx.1 (c.bound _ (step_lt h.1)) (hx.2 _ (step_lt h.1))
      (no_next c stop hx h))
  apply tight_close c hx hy xy out hk bnd wide long _ yv last
  obtain ⟨l,u,r,rest⟩ := arc
  exact ⟨l,u,r.mapPred (by rintro _ (rfl|h);exact hv;exact in_after h.1),rest⟩

#print axioms Track.one_end
#print axioms Track.tight_close
#print axioms Track.tight_middle
end WildCycles.Track
