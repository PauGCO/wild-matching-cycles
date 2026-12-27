import PairedFreshXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem anchor_exact (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=4*D) (length : m=3*D)
    (many : Picks D (Mask G c x)) (cap : Cap G m D)
    (large : 4≤D) (vs : Picks (2*D) (Rest c (After G c x))) :
    ∃a, After G c x a ∧ Covered D (Avoid G (Rest c (After G c x)) a) ∧
      ∃v,Rest c (After G c x) v ∧ G.red a v ∧ G.red x v := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  by_cases turn : ∃i j,Mask G c x i ∧ Mask G c x j ∧ i≠j ∧
      G.blue (Hpos (J:=G) c i) (c.v (step m j))
  · obtain ⟨i,j,hi,hj,ne,bridge⟩ := turn
    have bd := displaced_bound hx stop cap hi hj ne bridge
    refine ⟨_,⟨_,hi,rfl⟩,restrict_cov bd (fun _ q => ⟨q.1,off_blue hi q.1 q.2⟩),?_⟩
    have same : V (c.v i) := by
      refine ⟨⟨i,hi.1,rfl⟩,?_⟩
      rintro ⟨l,hl,e⟩
      have eq := c.simple _ _ (step_lt hl.1) hi.1 e
      exact no_next c stop hx hl (by rw [eq];exact hi.2)
    have one := bd.erase (x:=c.v i) ⟨same,G.bsymm _ _ (c.link _ hi.1)⟩
    obtain ⟨v,hv,avoid⟩ := has_extra vs ((spokes_cov c (cap c _ hx)).add one) (by omega)
    have rx : G.red x v := G.otherwise hx.1 hv.1.bd (hx.ne hv.1) (fun h => avoid (.inl ⟨hv.1,h⟩))
    have off : v≠c.v i := by rintro rfl;exact avoid (.inl ⟨same.1,hi.2⟩)
    exact ⟨_,hv,Classical.byContradiction (fun u => avoid (.inr ⟨⟨hv,off_blue hi hv u⟩,off⟩)),rx⟩
  have fixed : ∀i,Mask G c x i → Fixed G c x i := fun i hi j hj ne b => turn ⟨i,j,hi,hj,ne,b⟩
  have out := (c.outside_cover (k:=D) (by omega)).erase hx
  obtain ⟨a,ha,good⟩ := has_extra R.size (out.map mate) (by omega)
  have bd : mate a<n := by have := R.ba _ ha;unfold mate;split <;> omega
  have pair := G.pair (R.ba _ ha) bd (has_mate a)
  have off : ¬A (mate a) := fun h => only _ _ ha h (has_mate a).2 pair.2
  have ne : mate a≠x := by
    intro e
    obtain ⟨i,hi,h⟩ := ha
    exact no_next c stop hx hi (by rw [h,←e];exact G.bsymm _ _ pair.2)
  have hv : V (mate a) := by
    refine ⟨?_,off⟩
    apply Classical.byContradiction;intro u
    exact good ⟨mate a,⟨⟨bd,fun i hi e => u ⟨i,hi,e.symm⟩⟩,ne⟩,mate_back _⟩
  obtain ⟨j,hj,rfl⟩ := ha
  have set : Picks (D-1) (fun i => Mask G c x i ∧ i≠j) := drop_set many (one_cover j) (by omega)
  have red : Picks (D-1) (fun v => V v ∧ G.red (c.v (step m j)) v ∧ v≠mate (c.v (step m j))) := by
    obtain ⟨f,mem,inj⟩ := set
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro l hl;obtain ⟨hi,q⟩ := mem l hl
      refine ⟨twin c stop hx hi,fixed_red hx stop hi (fixed _ hi) hj q,?_⟩
      intro e
      exact fixed _ hi j hj q (by dsimp only at e;rw [e];exact G.bsymm _ _ pair.2)
    intro l t hl ht e
    exact inj _ _ hl ht (H_injective (mem l hl).1.1 (mem t ht).1.1 e)
  have bound : Covered (m-D) V := far_bound (fun _ h => in_after h) R.size (by omega)
  have tight : Covered D (Avoid G V (c.v (step m j))) := by
    apply (pick_or_cover _ _).resolve_left;intro over
    have total := picks_join (W:=fun v => V v ∧ v≠mate (c.v (step m j))) red over
      (fun _ r t => t.2 r.2.1) (fun _ r => ⟨r.1,r.2.2⟩)
      (fun _ t => ⟨t.1,by rintro rfl;exact t.2 pair.1⟩)
    have := count_le total (bound.erase hv);omega
  obtain ⟨i,hi,ij⟩ := first_at set (by omega)
  exact ⟨_,⟨_,hj,rfl⟩,tight,_,twin c stop hx hi,fixed_red hx stop hi (fixed _ hi) hj ij,
    fixed_x hx hi (fixed _ hi)⟩
#print axioms Track.anchor_exact
end WildCycles.Track
