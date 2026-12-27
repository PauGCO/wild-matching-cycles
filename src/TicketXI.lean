import SavedEdgeXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def NextSet (c : Tour n m G.blue) (x v : Nat) := ∃i,Mask G c x i ∧ Hpos (J:=G) c i=v

theorem coupon (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (size : 3*D<m)
    (top : Covered D (Mask G c x))
    (hi : Mask G c x i) (hj : Mask G c x j) (ne : j≠i) :
    (∃a v,(a=c.v (step m i) ∨ a=c.v (step m j)) ∧ Rest c (After G c x) v ∧ G.red a v ∧ ¬NextSet (G:=G) c x v ∧ ¬G.blue a v) ∧
    (∃a v,After G c x a ∧ Rest c (After G c x) v ∧ G.red a v ∧ G.red x v) := by
  let A := After G c x
  let V := Rest c A
  let S := Spoke G c x
  let H := NextSet (G:=G) c x
  have asize : Covered D A := top.map (fun k => c.v (step m k))
  have ssize : Covered D S := spokes_cov c top
  have hsize : Covered D H := top.map (Hpos (J:=G) c)
  have pick : Picks m (InTour c) := ⟨c.v,fun k h => ⟨k,h,rfl⟩,c.simple⟩
  have edge : ∀u,u<m → ¬S (c.v u) → ¬A (c.v u) → ¬A (c.v (step m u)) ∧ ¬H (c.v (step m u)) ∧
      ∃a v,(a=c.v (step m i) ∨ a=c.v (step m j)) ∧ (v=c.v u ∨ v=c.v (step m u)) ∧ G.red a v ∧ ¬G.blue a v := by
    intro u hu su au
    have ns : ¬Mask G c x u := fun h => su ⟨⟨u,hu,rfl⟩,h.2⟩
    refine ⟨?_,?_,saved_edge c hx no hi hj (Ne.symm ne) hu ns⟩
    · rintro ⟨v,hv,e⟩
      exact ns ((step_inj hv.1 hu (c.simple _ _ (step_lt hv.1) (step_lt hu) e)) ▸ hv)
    rintro ⟨v,hv,e⟩
    have eq := step_inj (step_lt hv.1) hu (c.simple _ _ (step_lt (step_lt hv.1)) (step_lt hu) e)
    exact au ⟨v,hv,congrArg c.v eq⟩
  constructor
  · obtain ⟨_,⟨u,hu,rfl⟩,off⟩ := has_extra pick (ssize.add (asize.add hsize)) (by omega)
    obtain ⟨na,nh,a,v,ha,hv,red,pure⟩ := edge u hu (fun t => off (.inl t)) (fun t => off (.inr (.inl t)))
    refine ⟨a,v,ha,?_,red,?_,pure⟩
    · rcases hv with rfl|rfl
      · exact ⟨⟨u,hu,rfl⟩,fun h => off (.inr (.inl h))⟩
      exact ⟨⟨_,step_lt hu,rfl⟩,na⟩
    rcases hv with rfl|rfl
    · exact fun h => off (.inr (.inr h))
    exact nh
  have nxt : Covered D (fun v => ∃u,u<m ∧ S (c.v (step m u)) ∧ c.v u=v) := by
    let pred := fun i => if i=0 then m-1 else i-1
    apply restrict_cov (top.map (fun i => c.v (pred i)))
    rintro _ ⟨u,hu,h,rfl⟩
    exact ⟨_,⟨step_lt hu,h.2⟩,congrArg c.v (show pred (step m u)=u by
      unfold pred step;split <;> split <;> omega)⟩
  obtain ⟨_,⟨u,hu,rfl⟩,off⟩ := has_extra pick (ssize.add (asize.add nxt)) (by omega)
  obtain ⟨na,_,a,v,ha,hv,red,pure⟩ := edge u hu (fun t => off (.inl t)) (fun t => off (.inr (.inl t)))
  have good : V v ∧ ¬S v := by
    rcases hv with rfl|rfl
    · exact ⟨⟨⟨u,hu,rfl⟩,fun h => off (.inr (.inl h))⟩,fun h => off (.inl h)⟩
    exact ⟨⟨⟨_,step_lt hu,rfl⟩,na⟩,fun h => off (.inr (.inr ⟨u,hu,h,rfl⟩))⟩
  exact ⟨a,v,ha.elim (fun h => ⟨i,hi,h.symm⟩) (fun h => ⟨j,hj,h.symm⟩),good.1,red,G.otherwise hx.1 good.1.1.bd (hx.ne good.1.1)
    (fun b => good.2 ⟨good.1.1,b⟩)⟩

theorem elite (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (size : m=3*D+1)
    (many : Picks D (Mask G c x)) (top : Covered D (Mask G c x)) (_large : 2≤D)
    (cap : LocalCap G c x D)
    (pair : Picks 2 (fun a => After G c x a ∧ Rest c (After G c x) (mate a))) :
    ∃a,After G c x a ∧ Covered D (Avoid G (Rest c (After G c x)) a) := by
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  by_cases mov : ∃i,Mask G c x i ∧ ¬Fixed G c x i
  · obtain ⟨i,hi,openi⟩ := mov
    exact ⟨_,⟨i,hi,rfl⟩,local_cost hx stop cap hi openi⟩
  obtain ⟨_,⟨i,hi,rfl⟩,im⟩ := first_at pair (by decide)
  obtain ⟨_,⟨⟨l,hl,rfl⟩,lm⟩,neq⟩ := has_extra pair (one_cover (c.v (step m i))) (by decide)
  obtain ⟨z,v,ha,hv,red,away,pure⟩ := (coupon hx no (by omega) top hi hl
    (by rintro rfl;exact neq rfl)).1
  obtain ⟨⟨j,hj,rfl⟩,ma⟩ : After G c x z ∧ Rest c (After G c x) (mate z) := by
    rcases ha with rfl|rfl
    · exact ⟨⟨i,hi,rfl⟩,im⟩
    exact ⟨⟨l,hl,rfl⟩,lm⟩
  let a := c.v (step m j)
  let A := After G c x
  let V := Rest c A
  have edge := G.pair (c.bound _ (step_lt hj.1)) ma.1.bd (has_mate _)
  let W := fun t => V t ∧ G.red a t ∧ ¬G.blue a t
  have extra : Picks (D-1) (fun u => W u ∧ u≠v) := by
    obtain ⟨f,mem,inj⟩ := drop_set (p:=D-1) many (one_cover j) (by omega)
    refine ⟨fun i => Hpos (J:=G) c (f i),?_,?_⟩
    · intro i hi
      obtain ⟨h,ne⟩ := mem _ hi
      exact ⟨⟨twin c stop hx h,fixed_red hx stop h
        (Classical.byContradiction (fun u => mov ⟨_,h,u⟩)) hj ne,
        fun b => mov ⟨_,h,fun fix => fix _ hj ne (G.bsymm _ _ b)⟩⟩,fun e => away ⟨_,h,e⟩⟩
    intro i k hi hk e
    exact inj _ _ hi hk (H_injective (G:=G) (c:=c) (mem _ hi).1.1 (mem _ hk).1.1 e)
  have pull := picks_join (W:=W) extra (Count.single v).1 (fun _ h e => h.2 e)
    (fun _ h => h.1) (by rintro _ rfl;exact ⟨hv,red,pure⟩)
  refine ⟨_,⟨j,hj,rfl⟩,(pick_or_cover D _).resolve_left ?_⟩
  intro too
  have all := picks_join (W:=fun u => V u ∧ G.red a u) pull (Count.single (mate a)).1
    (by rintro _ h rfl;exact h.2.2 edge.2) (fun _ h => ⟨h.1,h.2.1⟩)
    (by rintro _ rfl;exact ⟨ma,edge.1⟩)
  have total := picks_join (W:=V) all too (fun _ h b => b.2 h.2) (fun _ h => h.1) (fun _ h => h.1)
  have := count_le total (far_bound (fun _ h => in_after h) (regions_of c stop hx many).1.size (by omega))
  omega

#print axioms Track.coupon
#print axioms Track.elite
end WildCycles.Track
