import TrimArcXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem trim_paired (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=m+k)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (ds : 2≤d) (lo : d<D) (space : 2*D+d+1≤m) (len : 2≤k) (small : k≤D+1)
    (thin : m≤3*D) (cap : LocalCap G c x D) : Has n (2*k+d) G.red := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  apply trim_finish hx no width many top ds lo space len small
  by_cases prize : ∃a,A a ∧ Covered D (Avoid G V a)
  · exact .inl prize
  have fixed : ∀i,Mask G c x i → Fixed G c x i :=
    fun _ hi => Classical.byContradiction (fun h => prize ⟨_,⟨_,hi,rfl⟩,local_cost hx stop cap hi h⟩)
  have noMate : ∀a,A a → ¬V (mate a) := by
    intro a ha hv
    have pair := G.pair (R.ba _ ha) hv.1.bd (has_mate a)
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
    exact prize ⟨_,⟨_,hj,rfl⟩,tight⟩
  let Z := fun u => ∃a,A a ∧ mate a=u
  have zs : Picks D Z := by
    obtain ⟨f,h,inj⟩ := R.size
    exact ⟨fun i => mate (f i),fun _ hi => ⟨_,h _ hi,rfl⟩,fun i j hi hj e =>
      inj i j hi hj (mate_inj e)⟩
  have sub : ∀u,Z u → c.Out u ∧ u≠x := by
    rintro _ ⟨a,ha,rfl⟩
    have bd : mate a<n := by obtain ⟨i,h,e⟩ := in_after ha;rw [←e];exact H _ h
    have pair := G.pair (R.ba _ ha) bd (has_mate a)
    have off : ¬A (mate a) := fun h => only _ _ ha h (has_mate a).2 pair.2
    refine ⟨⟨bd,fun i h e => noMate _ ha ⟨⟨i,h,e.symm⟩,off⟩⟩,?_⟩
    intro e
    obtain ⟨i,hi,h⟩ := ha
    exact no_next c stop hx hi (by rw [h,←e];exact G.bsymm _ _ pair.2)
  have cut := (c.outside_cover (k:=D+1) (by omega)).erase hx
  right
  intro u hu ne
  obtain ⟨a,ha,e⟩ := all_if_full zs sub cut ⟨hu,ne⟩
  have w : Wild u a := by rw [←e];exact (has_mate a).symm
  have pair := G.pair hu.1 (R.ba _ ha) w
  apply restrict_cov ((spokes_cov c (top _ hu)).erase (x:=a) ⟨in_after ha,pair.2⟩)
  intro v t
  exact ⟨⟨t.1,(G.cover _ _ hu.1 t.1.bd (hu.ne t.1)).resolve_left t.2⟩,
    fun eq => t.2 (eq.symm ▸ pair.1)⟩

theorem trim_peak (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=m+k)
    (many : Picks D (Mask G c x))
    (top : ∀u : Tour n m G.blue,PairedRing (G:=G) u → ∀v,u.Out v → Covered D (Mask G u v))
    (ds : 2≤d) (lo : d<D) (space : 2*D+d+1≤m) (len : 2≤k) (small : k≤D+1)
    (thin : m≤3*D) : Has n (2*k+d) G.red := by
  by_cases pair : ∃y,c.Out y ∧ Picks D (Mask G c y) ∧ mate y<n
  · obtain ⟨y,hy,p,b⟩ := pair
    apply trim_paired H hy no width p (top c H) ds lo space len small thin
    intro C a sw _ _
    apply top C _ a sw.1
    intro i hi
    rcases sw.2.2.2 _ ⟨i,hi,rfl⟩ with ⟨j,h,e⟩|e
    · rw [←e];exact H _ h
    rwa [e]
  apply trim_finish hx no width many (top c H) ds lo space len small
  right
  intro u hu ne
  apply missed hu
  apply (pick_or_cover (D-1) _).resolve_left
  rw [show D-1+1=D by omega]
  intro p
  have bx : n≤mate x := Nat.le_of_not_gt (fun b => pair ⟨x,hx,many,b⟩)
  have bu : n≤mate u := Nat.le_of_not_gt (fun b => pair ⟨u,hu,p,b⟩)
  have := hx.1
  have := hu.1
  unfold mate at bx bu;split at bx <;> split at bu <;> omega
#check trim_peak
#print axioms Track.trim_paired
#print axioms Track.trim_peak
end WildCycles.Track
