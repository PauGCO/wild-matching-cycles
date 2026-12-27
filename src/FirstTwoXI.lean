import ChainLinkXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

theorem first_two
    (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (lim : k≤D) (large : 4≤D)
    (scale : k=m-2*D) (hk : 4≤k)
    (size : n=m+k) (half : 2*D≤m)  :
    Has n (D+(2*k-1)) G.red := by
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
  have xc : Count k c.Out := ⟨c.outsiders (by omega) (by omega),c.outside_cover (by omega)⟩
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


  have thin : Covered (k-1) Q := by
    apply restrict_cov (xc.2.erase hx)
    rintro y ⟨oy,i,hi,b⟩
    exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
  obtain ⟨q,le,qc⟩ := measure thin
  have qx : ∀u,Q u → c.Out u := fun _ h => h.1
  have stock : ∀u,c.Out u → Picks w (fun v => V v ∧ G.red u v) := by
    intro u h
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ h) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  by_cases pos : 2≤q
  · let P := fun u => c.Out u ∧ ¬Q u
    have pc : Count (k-q) P := (show Count (q+(k-q)) c.Out by
      rw [show q+(k-q)=k by omega];exact xc).split qc qx
    obtain ⟨f,a,b,z,v,i,l,row,ab,zu,left,right,pool⟩ := tight_ends R ac vc miss only large qc qx pos off
    refine near_gap (r:=1) (H:=2) R ac pc (fun _ h => h.1) qx (fun _ h t => h.2 t)
      pos (by omega) (by omega) (by omega) large (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) row ?_ left right zu ab (fun u h => rich _ h.1 h.2)
      (fun _ h => stock _ h.1) pool (by omega) ?_
    · intro y z hy hz _
      obtain ⟨f,mem,inj⟩ := many
      refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
      · intro i hi
        have l := common_H hx no hy (mem i hi)
        exact ⟨l.1,l.2,(common_H hx no hz (mem i hi)).2⟩
      intro i j hi hj e
      exact inj _ _ hi hj (H_injective (G:=G) (c:=c) (mem _ hi).1 (mem _ hj).1 e)
    exact fun _ h => reliable_count h (by omega) (top _ hx) (top _ h.1) (by omega)
  have cost : Covered 1 (fun u => A u ∧ ¬V (mate u)) := by
    apply restrict_cov ((qc.2.weaken (by omega : q≤1)).map mate)
    exact fun u h => ⟨mate u,(off u h.1 h.2).1,mate_back _⟩
  let hit := fun y => ∃v,V v ∧ G.red y v ∧ A (mate v)
  have use : ∀y,c.Out y → hit y → (∀u,A u → ¬V (mate u) → G.red y u) →
      (∀z,c.Out z → z≠y → ∀v,A v → G.red z v) → Has n (D+(2*k-1)) G.red := by
    intro y hy ty link all
    let T := fun u => u=y
    let P := fun u => c.Out u ∧ ¬T u
    have row : Row T 1 (fun _ => y) := ⟨fun _ _ => rfl,by intro i j hi hj;omega⟩
    have tx : ∀u,T u → c.Out u := fun u h => Eq.mpr (congrArg (fun v => c.Out v) (show u=y from h)) hy
    have pc : Count (k-1) P := (show Count (1+(k-1)) c.Out by
      rw [show 1+(k-1)=k by omega];exact xc).split (Count.single y) tx
    obtain ⟨a,b,z,u,l,ab,zu,left,right,pool,cut⟩ := saved_arm R ac vc large cost link (miss _ hy) ty
    exact solo_gap R ac pc (fun _ h => h.1) tx (fun _ h t => h.2 t) (by omega) (by omega)
      lim large (by omega) (by omega) rfl row (fun a b ha hb e => False.elim (e ((show a=y from ha).trans (show b=y from hb).symm)))
      left right zu ab (fun _ h => all _ h.1 h.2) (fun _ h => stock _ h.1) pool (by omega) cut
      (fun _ h => stock _ (tx _ h))
  apply Classical.byContradiction;intro nr
  have every : ∀y,c.Out y → ∀a,A a → G.red y a := by
    intro y hy
    by_cases h : Q y
    · have eq : ∀z,Q z → z=y := by
        intro z hz;apply Classical.byContradiction;intro ne
        have := two_roots qc hz h ne;omega
      have ot : ∀a,A a → ¬V (mate a) → mate a=y := fun _ a b => eq _ (off _ a b).1
      apply arm_or_all R ac vc large (fun _ z => in_after z) (fun _ z => z.1)
        top hy ot
      intro v hv red av
      exact nr (use y hy ⟨v,hv,red,av⟩
        (fun a ha f => by rw [←ot a ha f];exact (off _ ha f).2)
        (fun z hz ne => rich _ hz (fun t => ne (eq _ t))))
    exact rich _ hy h
  obtain ⟨E,_,cap,pool⟩ := free_count ac vc cost
  apply nr;apply plain_chain R xc.1 hk lim (by omega : k=w) every (pool.2.weaken cap) stock
  intro y hy v hv red av
  exact nr (use y hy ⟨v,hv,red,av⟩ (fun u h _ => every _ hy _ h) (fun z hz _ => every _ hz))

#check first_two
#print axioms Track.first_two
end WildCycles.Track
