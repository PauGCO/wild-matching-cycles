import EvenArmsXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}


theorem even_return
    (no : ¬ Has n (m+1) G.blue) (ring : ∀v,V v → InTour c v)
    (R : Regions G A V c.Out D) (ac : Count D A) (vc : Count (D+w) V)
    (pc : Count (k-q) P) (px : ∀u,P u → c.Out u)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (mates : Covered q (fun u => A u ∧ ¬V (mate u)))
    (rich : ∀x,P x → ∀v,A v → G.red x v)
    (stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v))
    (iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)))
    (scale : k+2=w+2*r)
    (hq : 2≤q) (lim : k≤D) (size : n=m+k) (mv : m=2*D+w)
    (slope : k+r≤D+3) (need : q<r)
    (tall : k+q≤2*k-r) (rr : 3≤r) (large : 5≤D)
    (left : Arm G A V x a (mate a) 2) (right : Arm G A V y b (mate b) 2) (ne : a≠b) :
    ∃j g,j+q+1≤D ∧ Row (fun v => V v ∧ ¬(v=mate a ∨ v=mate b)) j g ∧
      Arc G (fun v => (A v ∨ P v) ∨ Used g j v)
        (D+(2*k-r)-(2-1+(q+(q-1))+(2-1))) b a := by
  by_cases short : 2*k-r≤k+q+1
  · exact plain_path R ac vc mates pc px left right ne rich stock lim large (by omega) tall (by omega)
      (by omega) (by intro s j h l;omega)
  let j := k-(q+r+1)
  obtain ⟨g,h,bg⟩ := even_arms (j:=j) no ring R ac vc pc px top mates left.1 right.1 ne
     rich iso scale rr hq lim size mv slope (by unfold j;omega) (by unfold j;omega) need
  exact ⟨j,g,by unfold j;omega,h,by rw [show D+(2*k-r)-(2-1+(q+(q-1))+(2-1))=D+(k-q)+j by unfold j;omega];exact bg⟩

theorem even_many
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 5≤D)
    (scale : k+2=m-2*D+2*r)
    (size : n=m+k) (half : 2*D≤m) (slope : k+r≤D+3) (rr : 2≤r) (gk : r<k) (hk : 4≤k)
    (qc : Count q (ExceptionalBase G c x)) (qq : 2≤q) :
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
      rw [show D+(D+w)=m by unfold w;omega]
      exact ⟨⟨c.v,fun i h => ⟨i,h,rfl⟩,c.simple⟩,c.v,fun _ e => e⟩
    exact ring.split ac (fun _ h => in_after h)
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
  have mv : m=2*D+w := by unfold w;omega

  have qx : ∀u,Q u → c.Out u := fun _ h => h.1
  have ql : q<k := by
    have cap := (c.outside_cover (k:=k) (by omega)).erase hx
    have t : Covered (k-1) Q := by
      apply restrict_cov cap
      rintro y ⟨oy,i,hi,b⟩
      exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
    have := count_le qc.1 t
    omega
  by_cases easy : r≤q ∨ k<q+r
  · exact near_ring (U:=2) H hx no many top (by omega) (by omega) large (by omega)
      (by omega) gk scale (by omega) qc qq (by omega) (by omega) size half
  have poor : ∀y z,Q y → Q z → y≠z → Common G V D y z := by
    intro y z hy hz _
    obtain ⟨f,mem,inj⟩ := many
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro i hi
      have l := common_H hx no hy (mem i hi)
      exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
    intro i j hi hj e
    exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
  let P := fun u => c.Out u ∧ ¬Q u
  have px : ∀u,P u → c.Out u := fun _ t => t.1
  have pq : Sep P Q := fun _ p q => p.2 q
  have good : ∀x,P x → ∀v,A v → G.red x v := fun _ h => rich _ h.1 h.2
  obtain ⟨f,row,_⟩ := ordered_row id qc.1
  have fullP : Count (k-q) P := (show Count (q+(k-q)) c.Out by
    rw [show q+(k-q)=k by omega];exact ⟨xc,c.outside_cover (by omega)⟩).split qc qx
  have cost : Covered q (fun u => A u ∧ ¬V (mate u)) := by
    apply restrict_cov (qc.2.map mate)
    exact fun u t => ⟨mate u,(off u t.1 t.2).1,mate_back _⟩
  have stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v) := by
    intro x h
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  have iso : ∀a,A a → ¬(A (mate a) ∨ P (mate a)) := by
    intro a ha
    rintro (v|v)
    · exact only _ _ ha v (has_mate _).2 (G.pair (R.ba _ ha) (R.ba _ v) (has_mate _)).2
    exact v.2 (off a ha (fun h => R.vx _ h v.1)).1
  obtain ⟨E,_,eh,ec⟩ := free_count ac vc cost
  have supply : ∀v,Q v → Supply G A V v := fun _ h => tap hx no h many ec.2 (by omega)
  obtain ⟨a,b,ab,left,right⟩ := take_arms R (supply _ (row.mem 0 (by omega)))
    (supply _ (row.mem (q-1) (by omega)))
  exact join_return R px qx pq (by omega) (by omega) (by omega) row poor left right
    (fun e => ab (mate_inj e)) (even_return no (fun _ z => z.1) R ac vc fullP px top
      cost good stock iso scale qq lim size mv slope (by omega) (by omega) (by omega) large left right ab)

#check even_many
#print axioms Track.even_return
#print axioms Track.even_many
end WildCycles.Track
