import GrowthXI
import BoxesXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem with_many (R : Regions G A V X D) (large : 5≤D) (pc : Picks (r+1-2*q) P)
    (px : ∀u,P u → X u) (qx : ∀u,Q u → X u) (pq : Sep P Q)
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (hq : 1≤q) (bound : 2*q≤r+2) (small : q<D) (nes : r+2≤2*D)
    (pairs : Picks (r+2-(D+2*q)) (Later P))
    (row : Row Q q f) (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (ends : Anchors G A V (f 0) (f (q-1))) : Has n (D+r) G.red := by
  obtain ⟨a,b,z,u,i,l,ab,zu,left,right⟩ := ends
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  let E := i-1+(q+(q-1))+(l-1)
  have body : Arc G (fun v => A v ∨ P v) (D+r-E) b a := by
    by_cases few : r+1≤D+E
    · let p := r-E
      let d := D+r-E-p
      have facts : 2≤d ∧ d≤D ∧ p<d ∧ p≤r+1-2*q ∧ d+p+0+E=D+r := by
        unfold d p E;omega
      have fit : Fit G A P V (fun _ => False) (d+p) 0 a b :=
        base_fit (picks_mono R.size facts.2.1 (fun _ x => x))
          (picks_mono pc facts.2.2.2.1 (fun _ x => x)) (fun _ h t => R.ax _ h (px _ t))
          left.1 right.1 ab facts.1 facts.2.2.1
      obtain ⟨g,_,body⟩ := frame_arc fit (by omega) R.ba R.bv (fun _ h => R.bx _ (px _ h))
        R.av (fun _ h t => R.vx _ t (px _ h)) R.red rich
      rw [show D+r-E=d+p+0 by unfold d p;omega]
      obtain ⟨len,seq,ok,t⟩ := body
      exact ⟨len,seq,ok.mapPred (by rintro _ (a|⟨b,h,e⟩);exact a;omega),t⟩
    let m := r+1-(D+E)
    have sol := span_pairs (j:=m) R.size
      (picks_mono pc (by unfold m E;omega) (fun _ x => x))
      (fun _ x y => R.ax _ x (px _ y)) R.ba (fun _ y => R.bx _ (px _ y))
      rich (picks_mono pairs (by unfold m E;omega) (fun _ x => x)) (by unfold m E;omega)
      (by omega) left.1 right.1 ab
    rwa [show 2*D-1+m=D+r-E by unfold m;omega] at sol
  have fill := outside_arc R z u f row qx hq
    (fun _ _ h t ne => picks_mono (poor _ _ h t ne) (by omega) (fun _ g => g))
  obtain ⟨v,t,back,start,fin⟩ := side R qx left right zu fill
  have dis : Sep (fun v => A v ∨ P v) (fun v => Q v ∨ V v) := by
    rintro v (h|h) (t|t)
    · exact R.ax _ h (qx _ t)
    · exact R.av _ h t
    · exact pq _ h t
    · exact R.vx _ t (px _ h)
  have full : Has n (D+r-E+E) G.red := (body.join back dis start).close
    (by change 3≤D+r-E+E;unfold E;omega) fin
  rwa [show D+r-E+E=D+r by unfold E;omega] at full

theorem wide_partition (R : Regions G A V X D) (xc : Picks k X)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (even : n≤2*h) (large : 5≤D) (gap : 1≤j) (diff : j+2≤D)
    (one : ∃u,X u ∧ ¬Q u) (many : D+j≤k)
    (room : h+j+1≤D+k)
    (qx : ∀u,Q u → X u)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u)
    (rich : ∀x,X x → ¬Q x → ∀v,A v → G.red x v)
    (iso : ∀x,X x → ¬Q x → ∀v,A v → ¬G.blue x v)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y) : Has n (2*D+j) G.red := by
  let P := fun u => X u ∧ ¬Q u
  let r := D+j
  let b := min (r/2+1) (D-1)
  obtain ⟨q,le,pc,cap⟩ := upto Q b
  have small : q<D := by unfold b r at le;omega
  have limq : 2*q≤r+2 := by unfold b at le;omega
  have enough : q=b → r≤2*q := by unfold b r;omega
  have full : q=1 → Covered q Q := fun v => cap.resolve_left (by unfold b r;omega)
  have spill : Covered q Q → Picks (k-q) P :=
    fun cv => drop_set xc cv (by omega)
  have sp : Sep A P := fun _ h u => R.ax _ h u.1
  have red : ∀v,P v → ∀a,A a → G.red v a := fun _ h => rich _ h.1 h.2
  have isolated : ∀a,A a → ¬(A (mate a) ∨ P (mate a)) := by
    rintro a ha (u|u)
    · exact only _ _ ha u (has_mate _).2 (G.pair (R.ba _ ha) (R.ba _ u) (has_mate _)).2
    exact iso _ u.1 u.2 _ ha (G.bsymm _ _ (G.pair (R.ba _ ha) (R.bx _ u.1) (has_mate _)).2)
  have bd : ∀u,A u ∨ P u → u<2*h := fun _ t => Nat.lt_of_lt_of_le (t.elim (R.ba _) (fun q => R.bx _ q.1)) even
  by_cases lots : 1≤q
  · have avail : Picks (r+1-2*q) P := by
      rcases cap with done|cv
      · have := enough done
        obtain ⟨u,h⟩ := one
        exact ⟨fun _ => u,fun _ _ => h,by intro i l hi hl;omega⟩
      exact picks_mono (spill cv) (by unfold r;omega) (fun _ z => z)
    have pairs : Picks (r+2-(D+2*q)) (Later P) := by
      by_cases endp : r+2≤D+2*q
      · exact ⟨id,by intro i hi;omega,by intro i hi;omega⟩
      have all := spill (cap.resolve_left (by unfold b;omega))
      exact pair_stock R.size all sp bd isolated (by unfold r at *;omega)
    obtain ⟨f,row,ends⟩ := choose_ends R only miss (by omega) qx pc (by omega) full off
    have sol := with_many R large avail (fun _ h => h.1) qx (fun _ t p => t.2 p)
      red (by omega) limq small (by unfold r;omega) pairs row poor ends
    rwa [show D+r=2*D+j by unfold r;omega] at sol
  have all := spill (cap.resolve_left (by unfold b r;omega))
  have pairs := pair_stock (j:=j) R.size all sp bd isolated (by omega)
  obtain ⟨a,v,ha,hv,path⟩ := pair_path R.size (picks_mono all (by omega : D+j≤k-q) (fun _ z => z))
    sp R.ba (fun _ t => R.bx _ t.1) red pairs (by omega) (by omega)
  exact path.close (by omega) (red _ hv _ ha)


theorem early_ring (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (size : n=m+k) (even : n≤2*h) (large : 5≤D) (gap : 1≤j) (diff : j+2≤D)
    (outer : D+j≤k)
    (room : h+j+1≤D+k) :
    Has n (2*D+j) G.red := by
  let A := After G c x
  let V := Rest c A
  let Q := ExceptionalBase G c x
  have stop : Stuck G c := fun ⟨d,_⟩ => no ⟨d⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  have miss : ∀u,c.Out u → Covered D (Missing G A V u) := by
    intro u hu;apply restrict_cov (missed hu (top _ hu))
    exact fun _ t => ⟨t.1.elim in_after (fun l => l.1),t.2⟩
  have xc := c.outsiders (k:=k) (by omega) (by omega)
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
  have iso : ∀y,c.Out y → ¬Q y → ∀v,A v → ¬G.blue y v := by
    rintro y hy ok _ ⟨i,hi,rfl⟩;exact fun b => ok ⟨hy,i,hi,b⟩
  have one : ∃u,c.Out u ∧ ¬Q u := ⟨x,hx,by rintro ⟨_,i,hi,b⟩;exact no_next c stop hx hi b⟩
  apply wide_partition R xc miss only even large gap diff one outer room (fun _ z => z.1) off rich iso
  intro y z hy hz _
  obtain ⟨f,mem,inj⟩ := many
  refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
  · intro i hi
    have l := common_H hx no hy (mem i hi)
    exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
  intro i j hi hj e
  exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
#print axioms Track.early_ring
end WildCycles.Track
