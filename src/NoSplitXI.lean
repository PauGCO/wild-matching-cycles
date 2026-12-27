import ReversedRingXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem fork_common (hx : c.Out x) (hy : c.Out y) (no : ¬ Has n (m+1) G.blue) (width : n=4*D)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (large : 4≤D) (vs : Picks (2*D) (Rest c (After G c x)))
    (nr : ¬Has n (3*D) G.red) :
    ∃v,Rest c (After G c x) v ∧ G.red x v ∧ G.red y v := by
  let A := After G c x
  let V := Rest c A
  let S := Spoke G c x
  let T := Spoke G c y
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have cap : ∀u,c.Out u → Covered D (Avoid G V u) :=
    fun _ h => restrict_cov (missed h (top _ h)) (fun _ t => ⟨t.1.1,t.2⟩)
  apply Classical.byContradiction;intro split
  have t : Picks D (Avoid G V y) := by
    apply picks_mono (drop_set (p:=D) vs (cap _ hx) (by omega)) (Nat.le_refl _)
    intro v h
    exact ⟨h.1,fun e => split ⟨v,h.1,Classical.byContradiction (fun q => h.2 ⟨h.1,q⟩),e⟩⟩
  have xp : Picks D (fun v => V v ∧ G.red y v) := by
    apply picks_mono (drop_set (p:=D) vs (cap _ hy) (by omega)) (Nat.le_refl _)
    exact fun _ h => ⟨h.1,Classical.byContradiction (fun q => h.2 ⟨h.1,q⟩)⟩
  have Avo : ∀v,V v ∧ G.red y v → Avoid G V x v := fun v h => ⟨h.1,fun e => split ⟨v,h.1,e,h.2⟩⟩
  have st : Picks D (Avoid G V x) := picks_mono xp (Nat.le_refl _) Avo
  have xS := crowded hx (fun _ h => h.1) (top _ hx) st
  have yT := crowded hy (fun _ h => h.1) (top _ hy) t
  have sep : Sep S T := by
    intro v p q
    have r := all_if_full xp Avo (cap _ hx) (xS v p)
    exact (yT v q).2 r.2
  have pickT : Picks D T := by
    apply picks_mono t (Nat.le_refl _)
    intro v h
    exact ⟨h.1.1,(G.cover _ _ hy.1 h.1.1.bd (hy.ne h.1.1)).resolve_left h.2⟩
  have pos := on_positions (c:=c) (fun _ h => h.1) pickT
  have pm : Picks D (Mask G c y) := picks_mono pos (Nat.le_refl _) (fun _ t => ⟨t.1,t.2.2⟩)
  have fwd : ∀i,Mask G c y i → S (c.v (step m i)) := by
    intro i hi
    have old : T (c.v i) := ⟨⟨_,hi.1,rfl⟩,hi.2⟩
    have vn : V (c.v (step m i)) := by
      refine ⟨⟨_,step_lt hi.1,rfl⟩,?_⟩
      rintro ⟨l,hl,e⟩
      have eq := step_inj hl.1 hi.1 (c.simple _ _ (step_lt hl.1) (step_lt hi.1) e)
      subst l;exact sep _ ⟨⟨_,hi.1,rfl⟩,hl.2⟩ old
    have ry := G.otherwise hy.1 vn.1.bd (hy.ne vn.1) (no_next c stop hy hi)
    exact ⟨vn.1,(G.cover _ _ hx.1 vn.1.bd (hx.ne vn.1)).resolve_left (fun h => split ⟨_,vn,h,ry⟩)⟩
  obtain ⟨R,only⟩ := regions_of c stop hx many
  obtain ⟨R',only'⟩ := regions_of c stop hy pm
  have eq : ∀u,After G c y u → S u := by rintro _ ⟨i,hi,rfl⟩;exact fwd _ hi
  have back : ∀u,S u → After G c y u :=
    fun _ h => all_if_full R'.size eq (spokes_cov c (top _ hx)) h
  have Ared : RedBlock G A D := ⟨R.size,R.ba,only⟩
  have Sred : RedBlock G S D :=
    ⟨picks_mono R'.size (Nat.le_refl _) eq,fun _ h => h.1.bd,fun _ _ l r => only' _ _ (back _ l) (back _ r)⟩
  have Tred : RedBlock G T D := by
    refine ⟨pickT,fun _ h => h.1.bd,?_⟩
    rintro _ _ ⟨⟨i,hi,rfl⟩,bi⟩ ⟨⟨l,hl,rfl⟩,bl⟩ ne
    exact reverse_block hx no hi hl (fwd i ⟨hi,bi⟩).2 (fwd l ⟨hl,bl⟩).2 ne
  have off := avoid_mate hx (fun _ h => h.1) (top _ hx) st
  apply nr
  apply three_blocks Ared Sred Tred (fun v h p => (xS v p).1.2 h) sep
    (fun v q h => (yT v q).1.2 h) width (by omega) hx.1
  intro u h t
  have on : InTour c u := t.elim (fun p => in_after p) (fun r => r.elim And.left And.left)
  rcases h with rfl|e
  · exact hx.ne on rfl
  exact off (e ▸ on)
#print axioms Track.fork_common
end WildCycles.Track
