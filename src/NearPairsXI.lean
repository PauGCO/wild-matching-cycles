import LoneTopXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem near_pairs (no : ¬ Has n (m+1) G.blue) (width : n=m+D) (length : m=3*D-1)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (large : 4≤D) (vs : Picks (2*D) V) (sub : ∀v,V v → InTour c v) :
    FreshPair G c.Out V D := by
  intro j g late _ rigid
  have xs : Picks D c.Out := c.outsiders (by omega) (by omega)
  have matched : ∀u,c.Out u → u≠n-1 → c.Out (mate u) := by
    intro u hu ne
    have bd := hu.1
    have off := avoid_mate hu sub (top _ hu) (rigid u hu)
    exact ⟨by unfold mate;split <;> omega,fun i hi e => off ⟨_,hi,e.symm⟩⟩
  obtain ⟨a,ha,na⟩ := has_extra xs (one_cover (n-1)) (by omega)
  obtain ⟨b,hb,apart⟩ := has_extra xs (((one_cover a).add (one_cover (mate a))).add (one_cover (n-1))) (by omega)
  have nb : b≠n-1 := fun e => apart (.inr e)
  have sep : ∀u v,(u=a ∨ u=mate a) → (v=b ∨ v=mate b) → u≠v := by
    have ne : b≠a := fun h => apart (.inl (.inl h))
    have nm : b≠mate a := fun h => apart (.inl (.inr h))
    rintro u v (rfl|rfl) (rfl|rfl)
    · exact ne.symm
    · exact fun h => nm (by rw [h,mate_back])
    · exact nm.symm
    exact fun h => ne (mate_inj h.symm)
  have fresh : Picks (D+1) (fun v => V v ∧ ¬Used g j v) := drop_set vs (used_cov g j) (by omega)
  have p := on_positions (c:=c) (fun v h => sub v h.1) fresh
  obtain ⟨i,hi,x,y,hx,hy,xy,xv,yv⟩ := shared_red no ha (matched _ ha na) hb (matched _ hb nb)
    (has_mate _) (has_mate _) sep p (fun _ q => q.1) (by omega)
  have member : ∀u,u=a ∨ u=mate a ∨ u=b ∨ u=mate b → c.Out u := by
    rintro u (rfl|rfl|rfl|rfl)
    · exact ha
    · exact matched _ ha na
    · exact hb
    exact matched _ hb nb
  exact ⟨_,_,_,hi.2.1,hi.2.2,member x hx,member y hy,xy,xv,yv⟩


theorem near_anchor (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (length : m=3*D-1)
    (many : Picks D (Mask G c x)) (localb : LocalCap G c x D) (large : 4≤D) :
    ∃a, After G c x a ∧ Covered D (Avoid G (Rest c (After G c x)) a) := by
  let A := After G c x
  let V := Rest c A
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have R := (regions_of c stop hx many).1
  apply Classical.byContradiction;intro fail
  have fixed : ∀i,Mask G c x i → Fixed G c x i :=
    fun _ hi => Classical.byContradiction (fun h => fail ⟨_,⟨_,hi,rfl⟩,local_cost hx stop localb hi h⟩)
  obtain ⟨j,hj⟩ := first_at many (by omega)
  have set : Picks (D-1) (fun i => Mask G c x i ∧ i≠j) := drop_set many (one_cover j) (by omega)
  have red : Picks (D-1) (fun v => V v ∧ G.red (c.v (step m j)) v) := by
    obtain ⟨f,mem,inj⟩ := set
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro l hl;obtain ⟨hi,q⟩ := mem l hl
      exact ⟨twin c stop hx hi,fixed_red hx stop hi (fixed _ hi) hj q⟩
    intro l t hl ht e
    exact inj _ _ hl ht (H_injective (mem l hl).1.1 (mem t ht).1.1 e)
  have bound : Covered (m-D) V := far_bound (fun _ h => in_after h) R.size (by omega)
  apply fail
  refine ⟨_,⟨_,hj,rfl⟩,?_⟩
  apply (pick_or_cover _ _).resolve_left;intro over
  have total := picks_join (W:=V) red over (fun _ r t => t.2 r.2) (fun _ r => r.1) (fun _ r => r.1)
  have := count_le total bound;omega

#print axioms Track.near_pairs
#print axioms Track.near_anchor
end WildCycles.Track
