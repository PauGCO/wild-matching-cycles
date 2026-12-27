import TightXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem tight_local (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (cap : LocalCap G c x r) (le : D≤r) (out : m+k≤n) (hk : 2≤k)
    (lo : D≤d) (hi : d+2≤2*D)
    (wide : 2*D+d+2≤m) (long : D+k+d≤m) (room : 2*r+d+1≤m) :
    Has n (2*k+d) G.red := by
  obtain ⟨y,hy,ne⟩ := has_extra (c.outsiders (k:=2) (by decide) (by omega)) (one_cover x) (by decide)
  obtain ⟨u,v,hu,hv,uv,first,last⟩ := ends_for no hx hy (Ne.symm ne)
  obtain ⟨a,b,path,ua,hb⟩ := linked_arc (p:=d+1-D) hx no many top cap le (by omega)
    (by omega) (by omega) hu first
  rw [show D+(d+1-D)=d+1 by omega] at path
  exact tight_close c hv hu uv.symm out hk top wide long path ua (last _ hb)
theorem tight_capped (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (cap : Cap G m r) (le : D≤r) (out : m+k≤n) (hk : 2≤k)
    (lo : D≤d) (hi : d+2≤2*D)
    (wide : 2*D+d+2≤m) (long : D+k+d≤m) (room : 2*r+d+1≤m) :
    Has n (2*k+d) G.red := by
  exact tight_local hx no many top (fun U a sw _ _ => cap U a sw.1) le out hk lo hi wide long room

theorem tight_refund (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (out : m+k≤n) (hk : 2≤k)
    (wide : 2*D+d+2≤m) (long : D+k+d≤m) (pos : 2≤d)
    (enough : d≤r) (extra : D≤r) (nr : ¬ Has n (2*k+d) G.red) : LocalCap G c x r := by
  intro C a sw ha xa
  apply (pick_or_cover r _).resolve_left
  intro p
  have stop : Stuck G C := fun ⟨z,_⟩ => no ⟨z⟩
  have R := (regions_of C stop sw.1 p).1
  let T := fun v => After G C a v ∧ v≠x
  have stock : Picks r T := drop_set R.size (one_cover x) (by omega)
  have old : ∀v,T v → InTour c v :=
    fun v h => (sw.2.2.2 _ (in_after h.1)).resolve_right h.2
  obtain ⟨y,hy,yx⟩ := has_extra (c.outsiders (k:=2) (by omega) (by omega))
    (one_cover x) (by omega)
  have fin : ∀u,T u → G.red u a := by
    rintro u ⟨⟨i,hi,e⟩,_⟩
    rw [←e]
    exact G.rsymm _ _ (G.otherwise sw.1.1 (C.bound _ (step_lt hi.1)) (sw.1.2 _ (step_lt hi.1))
      (no_next C stop sw.1 hi))
  have sep : Sep T (fun v => v=a) := by
    rintro _ h rfl;exact sw.1.ne (in_after h.1) rfl
  by_cases contact : ∃b,T b ∧ G.red y b
  case neg =>
    have xc : After G C a x := by
      apply Classical.byContradiction;intro absent
      obtain ⟨v,hv,h⟩ := has_extra R.size (missed hy (top _ hy)) (by omega)
      have tv : T v := ⟨hv,by rintro rfl;contradiction⟩
      exact h ⟨old _ tv,fun e => contact ⟨_,tv,e⟩⟩
    have ya : G.red y a := by
      apply Classical.byContradiction;intro notRed
      have count := picks_join (W:=Avoid G (InTour c) y) stock (Count.single a).1 sep
        (fun v hv => ⟨old _ hv, fun e => contact ⟨_,hv,e⟩⟩) (by rintro _ rfl;exact ⟨ha,notRed⟩)
      have := count_le count (missed hy (top _ hy));omega
    obtain ⟨f,mem,inj⟩ := picks_mono stock enough (fun _ z => z)
    have body : Arc G T d (f 0) (f (d-1)) := by
      refine ⟨by omega,f,⟨mem,inj⟩,fun i h => (old _ (mem _ h)).bd,rfl,rfl,?_⟩
      intro i hi
      exact R.red _ _ (mem i (by omega)).1 (mem (i+1) hi).1
        (fun e => by have := inj i (i+1) (by omega) hi e;omega)
    have joined := body.join (Arc.one (G:=G) (P:=fun v => v=a) ha.bd rfl) sep (fin _ (mem _ (by omega)))
    obtain ⟨len,v,row,z⟩ := joined
    have path : Arc G (InTour c) (d+1) (f 0) a :=
      ⟨len,v,row.mapPred (by rintro _ (h|rfl);exact old _ h;exact ha),z⟩
    have xx : G.red x (f 0) := R.red _ _ xc (mem _ (by omega)).1 (mem _ (by omega)).2.symm
    exact nr (tight_close c hy hx yx out hk top wide long path xx (G.rsymm _ _ ya))
  obtain ⟨b,hb,yb⟩ := contact
  obtain ⟨u,hu,ne⟩ := has_extra stock (one_cover b) (by omega)
  obtain ⟨f,rf,first,last⟩ := ends_row (picks_mono stock enough (fun _ z => z)) pos hb hu (Ne.symm ne)
  have body : Arc G T d b u := by
    refine ⟨by omega,f,rf,fun i h => (old _ (rf.mem _ h)).bd,first,last,?_⟩
    intro i hi
    exact R.red _ _ (rf.mem i (by omega)).1 (rf.mem (i+1) hi).1
      (fun e => by have := rf.inj i (i+1) (by omega) hi e;omega)
  have joined := body.join (Arc.one (G:=G) (P:=fun v => v=a) ha.bd rfl) sep (fin _ hu)
  obtain ⟨len,v,row,z⟩ := joined
  have path : Arc G (InTour c) (d+1) b a :=
    ⟨len,v,row.mapPred (by rintro _ (h|rfl);exact old _ h;exact ha),z⟩
  exact nr (tight_close c hx hy (Ne.symm yx) out hk top wide long path yb (G.rsymm _ _ xa))

theorem tight_free (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (p : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (out : m+k≤n) (hk : 2≤k)
    (wide : 2*D+d+2≤m) (long : D+k+d≤m) (pos : 2≤d) (lo : D≤d) (hi : d+2≤2*D)
    (space : 3*d+1≤m) : Has n (2*k+d) G.red := by
  apply Classical.byContradiction;intro nr
  have cap := tight_refund (r:=(m-d-1)/2) hx no top out hk wide long pos (by omega) (by omega) nr
  exact nr (tight_local hx no p top cap (by omega) out hk lo hi wide long (by omega))


#print axioms Track.tight_free
#print axioms Track.tight_capped
end WildCycles.Track
