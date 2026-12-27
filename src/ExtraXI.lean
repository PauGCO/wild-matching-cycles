import SpokesXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem guard_finish
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count p P) (px : ∀u,P u → c.Out u)
    (ha : A a) (hb : A b) (sz : Count (2*B) W) (mw : Mates W) (wp : ∀v,W v → P v)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (pre : Guard G A P (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) W (D+p) (j-(B-1)) (j-(B-1)) a b)
    (large : 2≤D) (dense : m<3*(D+w-1-j)) :
    ∃g,Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+p+j) b a := by
  let T := fun v => V v ∧ ¬(v=mate a ∨ v=mate b)
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have step : ∃F,Fit G A P T F (D+p) j a b := by
    by_cases small : j=j-(B-1)
    · obtain ⟨f,e,g,F,H,ends,_⟩ := pre
      exact ⟨F,f,e,g,by rwa [←small] at H,ends⟩
    have pts : Picks (D+w-2) T :=
      drop_set vc.1 ((one_cover (mate a)).add (one_cover (mate b))) (by omega)
    exact guarded no sz mw (fun _ z => px _ (wp _ z)) (ac.sum pc ap)
      (fun _ z t => ap _ z (wp _ t)) wp ha hb (fun _ h => ring _ h.1)
      pts (by omega) (by omega) (by omega) (by omega) pre
  obtain ⟨F,fit⟩ := step
  exact frame_arc fit (by omega) R.ba (fun _ t => R.bv _ t.1)
    (fun _ h => R.bx _ (px _ h)) (fun _ h t => R.av _ h t.1)
    (fun _ h t => R.vx _ t.1 (px _ h)) R.red rich

theorem few_contacts {E : Nat}
    (ring : ∀v,V v → InTour c v) (R : Regions G A V c.Out D)
    (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count p P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (ec : Count E (Unclaimed A V)) (mw : Mates W) (wp : ∀v,W v → P v)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (order : D+p=(n+1)/2+B) (few : ¬Picks (B+1) (Later P)) :
    Picks E (fun x => P x ∧ ¬W x ∧ Picks (w+1) (fun v => V v ∧ G.red x v)) := by
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have bd : ∀u,A u ∨ P u → u<2*((n+1)/2) := by
    intro v h
    have : v<n := h.elim (R.ba _) (fun t => (px _ t).1)
    omega
  obtain ⟨f,mem,inj⟩ := ec.1
  refine ⟨fun i => mate (f i),?_,fun i j a b e => inj _ _ a b (mate_inj e)⟩
  intro i hi
  have v := mem _ hi
  have inside := R.bv _ v.1
  have pv := occupied ac.1 pc.1 ap bd iso order few
    (by omega : f i<2*((n+1)/2)) (fun h => R.av _ h v.1)
    (fun h => R.vx _ v.1 (px _ h)) v.2
  have mv : V (mate (mate (f i))) := by rw [mate_back];exact v.1
  exact ⟨pv,fun h => R.vx _ mv (px _ (wp _ (mw _ h))),
    better vc (px _ pv) ring (top _ (px _ pv)) mv⟩

theorem double_arm {U : Nat}
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count (k-q) P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (mates : Covered q (fun u => A u ∧ ¬V (mate u)))
    (ha : A a) (hb : A b) (ne : a≠b)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (scale : k+U=w+2*r) (four : 4≤U) (five : U≤5)
    (hq : 1≤q) (lim : k≤D) (size : n=m+k) (mv : m=2*D+w)
    (slope : k+r≤D+2) (order : j+q+r+1=k) (pos : 0<j)
    (need : U+q<r+3) :
    ∃g,Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v) (D+(k-q)+j) b a := by
  let B := r+3-(U+q)
  have posB : 0<B := by unfold B;omega
  have ap : Sep A P := fun _ h t => R.ax _ h (px _ t)
  have dense : m<3*(D+w-1-j) := by omega
  obtain ⟨E,low,high,ec⟩ := free_count ac vc mates
  by_cases extra : Picks B (Later P)
  · obtain ⟨W,sz,mw,wp⟩ := reserve_pairs extra
    have pcost := count_le (picks_mono (Q:=P) sz.1 (Nat.le_refl _) wp) pc.2
    have stock : Picks (k-q-2*B) (fun x => P x ∧ ¬W x ∧ Picks w (fun v => V v ∧ G.red x v)) := by
      apply picks_mono (drop_set (p:=k-q-2*B) pc.1 sz.2 (by omega)) (Nat.le_refl _)
      rintro x ⟨h,hw⟩
      refine ⟨h,hw,?_⟩
      apply picks_mono (drop_set (p:=w) vc.1 (missed (px _ h) (top _ (px _ h))) (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨ring _ t.1,u⟩)⟩
    refine guard_finish no ring R ac vc pc px ha hb sz mw wp rich
      (guard_start R ac pc px ec.2 ha hb ne (by omega) (by omega) mw wp stock ?_) (by omega) dense
    intro i hi
    have t : 2≤w-2-i ∧ q+2≤k-q-2*B-i := by unfold B at *;omega
    have f := Nat.mul_le_mul_right (w-2-i) (show (q+1)+1≤k-q-2*B-i by omega)
    have big := Nat.mul_le_mul_left (q+1) t.1
    rw [Nat.add_mul,Nat.one_mul] at f
    omega
  have count : D+(k-q)=(n+1)/2+(B-1) := by unfold B;omega
  have bd : ∀u,A u ∨ P u → u<2*((n+1)/2) := by
    intro v h
    have : v<n := h.elim (R.ba _) (fun t => (px _ t).1)
    omega
  have pairs := pair_stock (j:=B-1) ac.1 pc.1 ap bd iso (by omega)
  obtain ⟨W,sz,mw,wp⟩ := reserve_pairs pairs
  have stock := few_contacts ring R ac vc pc px top ec mw wp iso count
    (by rwa [show B-1+1=B by omega])
  refine guard_finish no ring R ac vc pc px ha hb sz mw wp rich
    (guard_start R ac pc px ec.2 ha hb ne (by omega) (by omega) mw wp stock ?_) (by omega) dense
  intro i hi
  have t : i+2≤w+1-2 := by unfold B at *;omega
  have big := Nat.mul_le_mul_left (E-i) (show 2≤w+1-2-i by omega)
  omega

#print axioms Track.few_contacts
#print axioms Track.double_arm
end WildCycles.Track
