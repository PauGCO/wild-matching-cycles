import SoloGapXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem saved_arm
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (lt : 4≤D) (cost : Covered 1 (fun u => A u ∧ ¬V (mate u)))
    (link : ∀u,A u → ¬V (mate u) → G.red x u)
    (miss : Covered D (Missing G A V x))
    (hit : ∃v,V v ∧ G.red x v ∧ A (mate v)) :
    ∃a b z u l, a≠b ∧ z≠u ∧ Arm G A V x a z 2 ∧ Arm G A V x b u l ∧
        Covered (w+2) (Loose A V a b) ∧ Loose A V a b z := by
  obtain ⟨z,hz,xz,az⟩ := hit
  let a := mate z
  have left : Arm G A V x a z 2 :=
    ⟨az,xz,.inr ⟨rfl,hz,G.rsymm _ _ (G.pair (R.bv _ hz) (R.ba _ az) (has_mate _)).1⟩⟩
  rcases pick_or_cover 0 (fun u => A u ∧ ¬V (mate u)) with one|none
  · obtain ⟨b,hb⟩ := first_at one (by omega)
    have ne : a≠b := by intro e;exact hb.2 (by rw [←e];unfold a;rw [mate_back];exact hz)
    obtain ⟨E,_,cap,pool⟩ := free_count ac vc cost
    have cheap : Covered (w+1+1) (Loose A V a b) := by
      apply restrict_cov ((pool.2.weaken cap).add (one_cover (mate a)))
      rintro v ⟨h,no|t|t⟩
      · exact .inl ⟨h,no⟩
      · exact .inr (by rw [←t,mate_back])
      exact False.elim (hb.2 (by rw [←t,mate_back];exact h))
    exact ⟨a,b,z,b,1,ne,fun e => R.av _ hb.1 (e ▸ hz),left,
      ⟨hb.1,link _ hb.1 hb.2,.inl ⟨rfl,rfl⟩⟩,cheap,⟨hz,.inr (.inl rfl)⟩⟩
  have trip : Picks 3 (fun b => A b ∧ V (mate b)) := by
    apply picks_mono (drop_set (p:=3) ac.1 none (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨t.1,u⟩)⟩
  obtain ⟨b,u,l,ba,right,bz⟩ := arm_small R lt trip miss a
  refine ⟨a,b,z,u,l,ba.symm,?_,left,right,lock_count ac vc none a b,⟨hz,.inr (.inl rfl)⟩⟩
  intro e
  rcases bz with h|h
  · exact R.av _ right.1 ((e.trans h) ▸ hz)
  exact ba (by unfold a;rw [e,h,mate_back])

theorem full_chain (R : Regions G A V X D) (xc : Picks k X)
    (hk : 4≤k) (lim : k≤D)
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

theorem plain_chain (R : Regions G A V X D) (xc : Picks k X)
    (hk : 4≤k) (lim : k≤D) (kw : k=w)
    (rich : ∀u,X u → ∀v,A v → G.red u v)
    (ec : Covered (w+1) (Unclaimed A V))
    (stock : ∀x,X x → Picks w (fun v => V v ∧ G.red x v))
    (blank : ∀x,X x → ∀v,V v → G.red x v → ¬A (mate v)) :
    Has n (D+(2*k-1)) G.red := by
  apply full_chain R xc hk lim rich
  intro x y hx hy
  let F := Unclaimed A V
  have sub : ∀u,X u → Picks w (fun v => F v ∧ G.red u v) :=
    fun u hu => picks_mono (stock _ hu) (Nat.le_refl _)
      (fun _ t => ⟨⟨t.1,blank _ hu _ t.1 t.2⟩,t.2⟩)
  have few : Covered 1 (fun v => F v ∧ ¬G.red y v) := by
    apply (pick_or_cover _ _).resolve_left;intro over
    have := count_le (picks_join over (sub _ hy) (fun _ t h => t.2 h.2)
      (fun _ t => t.1) (fun _ t => t.1)) ec
    omega
  apply picks_mono (drop_set (p:=k-1) (sub _ hx) few (by omega)) (Nat.le_refl _)
  exact fun _ t => ⟨t.1.1.1,t.1.2,Classical.byContradiction (fun h => t.2 ⟨t.1.1,h⟩)⟩

#print axioms Track.plain_chain
end WildCycles.Track
