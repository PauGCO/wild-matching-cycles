import TrimEndXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem trim_regions (R : Regions G A V c.Out D)
    (inside : ∀u,A u → InTour c u) (ha : A a)
    (ds : 2≤d) (lo : d<D) (space : 2*D+d+1≤m) :
    ∃P, P a ∧ (∀u,P u → A u) ∧ Regions G P (Rest c P) c.Out d ∧
        Picks (2*D+1) (Rest c P) ∧ ∃v,A v ∧ Rest c P v := by
  obtain ⟨f,h,inj⟩ := drop_set (p:=d-1) R.size (one_cover a) (by omega)
  let P := fun u => Used f (d-1) u ∨ u=a
  have num : Count d P := by
    have r : Row A (d-1) f := ⟨fun _ q => (h _ q).1,inj⟩
    have eq := (Count.row f r).sum (Count.single a)
      (by rintro _ ⟨i,hi,rfl⟩ e;exact (h i hi).2 e)
    rwa [show d-1+1=d by omega] at eq
  have sub : ∀u,P u → A u := by
    rintro u (⟨i,hi,rfl⟩|rfl)
    · exact (h i hi).1
    exact ha
  have all : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨_,hi,rfl⟩,c.simple⟩
  have count : Picks (2*D+1) (Rest c P) := drop_set all num.2 (by omega)
  obtain ⟨v,hv,off⟩ := has_extra R.size num.2 lo
  refine ⟨P,.inr rfl,sub,?_,count,v,hv,inside _ hv,off⟩
  exact ⟨num.1,fun _ hp => R.ba _ (sub _ hp),fun _ h => h.1.bd,R.bx,
    fun _ e q => q.2 e,fun _ t => R.ax _ (sub _ t),fun _ h u => u.ne h.1 rfl,
    fun _ _ i j => R.red _ _ (sub _ i) (sub _ j)⟩

theorem trim_finish (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=m+k)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (ds : 2≤d) (lo : d<D) (space : 2*D+d+1≤m) (len : 2≤k) (bound : k≤D+1)
    (either : (∃a,After G c x a ∧ Covered D (Avoid G (Rest c (After G c x)) a)) ∨
      ∀u,c.Out u → u≠x → Covered (D-1) (Avoid G (InTour c) u)) :
    Has n (2*k+d) G.red := by
  let A := After G c x
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have R := (regions_of c stop hx many).1
  have xs : Picks k c.Out := c.outsiders (by omega) (by omega)
  have inside : ∀u,A u → InTour c u := fun _ h => in_after h
  have rich : ∀u,A u → G.red x u := by
    rintro _ ⟨i,h,rfl⟩
    exact G.otherwise hx.1 (c.bound _ (step_lt h.1)) (hx.2 _ (step_lt h.1)) (no_next c stop hx h)
  rcases either with ⟨a,ha,ca⟩|light
  · obtain ⟨P,hp,sub,regions,vs,_⟩ := trim_regions R inside ha ds lo space
    apply trim_elite regions ds xs vs len bound (fun _ h => h.1) (fun _ h => inside _ (sub _ h))
      top hp _ hx (fun _ h => rich _ (sub _ h))
    apply restrict_cov ca
    intro v h
    exact ⟨⟨h.1.1,fun q => h.2 (R.red _ _ ha q (fun e => h.1.2 (e ▸ hp)))⟩,h.2⟩
  obtain ⟨y,hy,yx⟩ := has_extra xs (one_cover x) (by omega)
  obtain ⟨b,hb,hit⟩ := has_extra R.size (light _ hy yx) (by omega)
  have yb : G.red y b := Classical.byContradiction (fun q => hit ⟨inside _ hb,q⟩)
  obtain ⟨P,hp,sub,regions,vs,w,hw,wp⟩ := trim_regions R inside hb ds lo space
  obtain ⟨a,ha,ne⟩ := has_extra regions.size (one_cover b) (by omega)
  have ck : ∀u,c.Out u → Covered D (Avoid G (Rest c P) u) :=
    fun u h => restrict_cov (missed h (top _ h)) (fun _ q => ⟨q.1.1,q.2⟩)
  have spare : ∀u,c.Out u → u≠x → Covered (D-1) (Avoid G (Rest c P) u) :=
    fun u h t => restrict_cov (light _ h t) (fun _ q => ⟨q.1.1,q.2⟩)
  obtain ⟨v,hv,avoid⟩ := has_extra vs (((ck _ hx).add (spare _ hy yx)).add (one_cover w)) (by omega)
  have vx := Classical.byContradiction (fun r : ¬G.red x v => avoid (.inl (.inl ⟨hv,r⟩)))
  have vy := Classical.byContradiction (fun r : ¬G.red y v => avoid (.inl (.inr ⟨hv,r⟩)))
  exact trim_seed regions ds xs vs len bound ck hy hx yx (fun _ h _ t => spare _ h t)
    ha hp ne yb hv wp (fun e => avoid (.inr e)) vy vx (rich _ hw)
    (R.red _ _ (sub _ ha) hw (fun e => wp.2 (e ▸ ha)))
#print axioms Track.trim_finish
end WildCycles.Track
