import Anchors
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {c : Tour n m J.blue} {T : Nat → Prop}

/-- Rows are clique indices, columns are positions outside the clique. -/
def Edge (J : Game n) (c : Tour n m J.blue) (x : Nat) (T : Nat → Prop) (i v : Nat) :=
  Mask J c x i ∧ T v ∧ J.red (c.v (step m i)) v

def AvoidsOne (R : Adj) := ∀a,∃i v,R i v ∧ i≠a
def AvoidsTwo (R : Adj) := ∀a b,∃i v,R i v ∧ i≠a ∧ i≠b
def Compatible (R S : Adj) := ∃i v j w,R i v ∧ S j w ∧ i≠j ∧ v≠w

/-- Two sets reaching at least two and three distinct anchors respectively
can fail to combine only if every choice uses the same position. -/
theorem one_column {R S : Adj} (first : AvoidsOne R) (second : AvoidsTwo S)
    (no : ¬Compatible R S) : ∃z,∀i v,R i v ∨ S i v → v=z := by
  obtain ⟨i,z,e,_⟩ := first 0
  obtain ⟨j,w,f,ne⟩ := first i
  have same : ∀u v,R u v → v=z := by
    intro u v h
    obtain ⟨b,t,k,n1,n2⟩ := second i u
    have e1 : z=t := Classical.byContradiction (fun g => no ⟨i,z,b,t,e,k,n1.symm,g⟩)
    have e2 : v=t := Classical.byContradiction (fun g => no ⟨u,v,b,t,h,k,n2.symm,g⟩)
    exact e2.trans e1.symm
  refine ⟨z,?_⟩
  intro u v h
  rcases h with p|p
  · exact same u v p
  apply Classical.byContradiction;intro diff
  by_cases a : u=i
  · exact no ⟨j,w,u,v,f,p,by omega,by rw [same j w f];exact (Ne.symm diff)⟩
  exact no ⟨i,z,u,v,e,p,(Ne.symm a),(Ne.symm diff)⟩

theorem two_left (h : Picks 4 P) (a b : Nat) :
    ∃i j,P i ∧ i≠a ∧ i≠b ∧ P j ∧ j≠a ∧ j≠b ∧ i≠j := by
  obtain ⟨i,hi,e⟩ := has_extra h ((one_cover a).add (one_cover b)) (by decide)
  obtain ⟨j,hj,f⟩ := has_extra h (((one_cover a).add (one_cover b)).add (one_cover i)) (by decide)
  exact ⟨i,j,hi,fun p => e (.inl p),fun p => e (.inr p),hj,fun p => f (.inl (.inl p)),
    fun p => f (.inl (.inr p)),fun p => f (.inr p.symm)⟩

theorem three_choices (hx : c.Out x) (stop : Stuck J c) (cap : Cap J m r)
    (many : Picks 4 (Mask J c x)) (inside : ∀v,T v → Rest c (After J c x) v)
    (large : Picks (r+1) T) (common : ∀i,Mask J c x i → T (Hpos (J:=J) c i)) :
    AvoidsTwo (Edge J c x T) := by
  intro a b
  obtain ⟨i,j,hi,ia,ib,hj,ja,jb,ne⟩ := two_left many a b
  rcases anchor_pair hx stop cap hi hj ne inside large (common i hi) with ⟨v,hv,h⟩|⟨v,hv,h⟩
  · exact ⟨i,v,⟨hi,hv,h⟩,ia,ib⟩
  exact ⟨j,v,⟨hj,hv,h⟩,ja,jb⟩

theorem two_choices (hx : c.Out x) (stop : Stuck J c) (cap : Cap J m r)
    (many : Picks 4 (Mask J c x)) (inside : ∀v,T v → Rest c (After J c x) v)
    (large : Picks (r+1) T)
    (two : Picks 2 (fun i => Mask J c x i ∧ T (Hpos (J:=J) c i))) :
    AvoidsOne (Edge J c x T) := by
  intro a
  obtain ⟨i,⟨hi,hit⟩,ia⟩ := has_extra two (one_cover a) (by decide)
  obtain ⟨j,hj,off⟩ := has_extra many ((one_cover a).add (one_cover i)) (by decide)
  have ne : i≠j := fun e => off (.inr e.symm)
  rcases anchor_pair hx stop cap hi hj ne inside large hit with ⟨v,hv,h⟩|⟨v,hv,h⟩
  · exact ⟨i,v,⟨hi,hv,h⟩,ia⟩
  exact ⟨j,v,⟨hj,hv,h⟩,fun e => off (.inl e)⟩

theorem H_inj (c : Tour n m J.blue) (a : i<m) (b : j<m)
    (e : Hpos (J:=J) c i=Hpos (J:=J) c j) : i=j :=
  step_inj a b (step_inj (step_lt a) (step_lt b)
    (c.simple _ _ (step_lt (step_lt a)) (step_lt (step_lt b)) e))

/-- If all assignments use just one position, the contact set has size at most r+1. -/
theorem column_bound (hx : c.Out x) (stop : Stuck J c) (cap : Cap J m r)
    (many : Picks 4 (Mask J c x)) (inside : ∀v,T v → Rest c (After J c x) v)
    (common : ∀i,Mask J c x i → T (Hpos (J:=J) c i))
    (pin : ∀i v,Edge J c x T i v → v=z) : Covered (r+1) T := by
  obtain ⟨a,b,ha,_,_,hb,_,_,ne⟩ := two_left many 0 0
  have pick : ∃i j,Mask J c x i ∧ Mask J c x j ∧ i≠j ∧ Hpos (J:=J) c i≠z := by
    by_cases h : Hpos (J:=J) c a=z
    · exact ⟨b,a,hb,ha,ne.symm,fun eq => ne (H_inj c ha.1 hb.1 (h.trans eq.symm))⟩
    exact ⟨a,b,ha,hb,ne,h⟩
  obtain ⟨i,j,hi,hj,ij,off⟩ := pick
  have hit := common _ hi
  have bridge := J.bsymm _ _ (off_blue hj (inside _ hit)
    (fun h => off (pin _ _ ⟨hj,hit,h⟩)))
  have count := displaced_bound hx stop cap hi hj ij bridge
  apply restrict_cov (count.add (one_cover z))
  intro v hv
  by_cases eq : v=z
  · exact .inr eq
  exact .inl ⟨inside _ hv,off_blue hi (inside _ hv) (fun h => eq (pin _ _ ⟨hi,hv,h⟩))⟩

theorem simultaneous (hx : c.Out x) (stop : Stuck J c) (cap : Cap J m r)
    (many : Picks 4 (Mask J c x)) (inside : ∀v,T v → Rest c (After J c x) v)
    (large : Picks (r+2) T) (common : ∀i,Mask J c x i → T (Hpos (J:=J) c i))
    {R : Adj} (first : AvoidsOne R) : Compatible R (Edge J c x T) := by
  apply Classical.byContradiction;intro no
  have other := three_choices hx stop cap many inside (picks_mono large (by omega) (fun _ h => h)) common
  obtain ⟨z,pin⟩ := one_column first other no
  have cover := column_bound hx stop cap many inside common (fun i v h => pin i v (.inr h))
  obtain ⟨_,yes,absent⟩ := has_extra large cover (by omega)
  exact absent yes

#print axioms Degree.one_column
#print axioms Degree.two_choices
#print axioms Degree.three_choices
#print axioms Degree.column_bound
#print axioms Degree.simultaneous
end WildCycles.Degree
