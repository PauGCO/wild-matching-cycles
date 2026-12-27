import NearJoinerXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}


theorem smaller_cap (hx : c.Out x) (no : ¬ Has n (m+1) G.blue) (width : n=m+D)
    (length : m=3*D-1) (large : 4≤D)
    (many : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (localb : LocalCap G c x D) : Has n (3*D-1) G.red := by
  let A := After G c x
  have stop : Stuck G c := fun ⟨z,_⟩ => no ⟨z⟩
  have allA := (regions_of c stop hx many).1
  obtain ⟨a,ma,budget⟩ := near_anchor hx no length many localb large
  obtain ⟨w,hw,wa⟩ := has_extra allA.size (one_cover a) (by omega)
  let W := fun u => A u ∧ u≠w
  let V := Rest c W
  have ha : W a := ⟨ma,Ne.symm wa⟩
  have R : Regions G W V c.Out (D-1) := by
    exact ⟨drop_set allA.size (one_cover w) (by omega),fun _ h => allA.ba _ h.1,fun _ h => h.1.bd,
      allA.bx,fun _ t q => q.2 t,fun _ t => allA.ax _ t.1,fun _ h t => t.ne h.1 rfl,
      fun _ _ h t => allA.red _ _ h.1 t.1⟩
  have ca : Covered D (Avoid G V a) := by
    apply restrict_cov budget
    intro v h
    exact ⟨⟨h.1.1,fun q => h.2 (allA.red _ _ ma q (fun e => h.1.2 (e ▸ ha)))⟩,h.2⟩
  have start : ∃v,V v ∧ G.red a v ∧ G.red x v := by
    refine ⟨w,⟨in_after hw,fun t => t.2 rfl⟩,allA.red _ _ ma hw (Ne.symm wa),?_⟩
    obtain ⟨l,h,rfl⟩ := hw;exact G.otherwise hx.1 (c.bound _ (step_lt h.1))
      (hx.2 _ (step_lt h.1)) (no_next c stop hx h)
  have xs : Picks D c.Out := c.outsiders (by omega) (by omega)
  have xc : Covered D c.Out := c.outside_cover (by omega)
  have all : Picks m (InTour c) := ⟨c.v,fun i h => ⟨_,h,rfl⟩,c.simple⟩
  have ac : Covered D A := (top _ hx).map (fun i => c.v (step m i))
  have vs : Picks (2*D) V := drop_set all (ac.erase hw) (by omega)
  have cov : ∀u,c.Out u → Covered D (Avoid G V u) :=
    fun _ h => restrict_cov (missed h (top _ h)) (fun _ t => ⟨t.1.1,t.2⟩)
  let P := fun u => ∃b,W b ∧ a≠b ∧ G.red u b
  have ok : P x := by
    obtain ⟨b,hb,ne⟩ := has_extra R.size (one_cover a) (by omega)
    refine ⟨b,hb,Ne.symm ne,?_⟩
    obtain ⟨i,hi,rfl⟩ := hb.1
    exact G.otherwise hx.1 (c.bound _ (step_lt hi.1)) (hx.2 _ (step_lt hi.1)) (no_next c stop hx hi)
  have bound : ∀u,c.Out u → ¬P u → Covered (D-2) (Avoid G V u) := by
    intro u hu missedA
    obtain ⟨p,hp,np⟩ := has_extra R.size (one_cover a) (by omega)
    obtain ⟨q,hq,nq⟩ := has_extra R.size ((one_cover p).add (one_cover a)) (by omega)
    have h : ∀b,W b → b≠a → Spoke G c u b := by
      intro b hb e
      have t := in_after hb.1
      exact ⟨t,(G.cover _ _ hu.1 t.bd (hu.ne t)).resolve_left (fun r => missedA ⟨b,hb,e.symm,r⟩)⟩
    have bd := ((spokes_cov c (top _ hu)).erase (h _ hp np)).erase
      (x:=q) ⟨h _ hq (fun e => nq (.inr e)),fun e => nq (.inl e)⟩
    rw [show D-1-1=D-2 by omega] at bd
    apply restrict_cov bd
    intro v t
    exact ⟨⟨⟨t.1.1,(G.cover _ _ hu.1 t.1.1.bd (hu.ne t.1.1)).resolve_left t.2⟩,
      fun e => t.1.2 (e.symm ▸ hp)⟩,fun e => t.1.2 (e.symm ▸ hq)⟩
  have near := fun u (hu : c.Out u) => near_common hx no length (top _ hx) large hw hu
  have extra := near_pairs no width length top large vs (fun _ h => h.1)
  obtain ⟨y,⟨b,hb,ab,yb⟩,path⟩ := balance_path xc vs cov large (R.ax _ ha) ca ok near start
    bound extra (fun _ h => h) hx xs xc (by omega)
  have res := long_end R (by omega) ha hb ab yb (.inr path)
  rwa [show 2*D+(D-1)=3*D-1 by omega] at res

theorem smaller_peak (H : PairedRing (G:=G) c) (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (width : n=m+D) (length : m=3*D-1) (large : 4≤D)
    (many : Picks D (Mask G c x))
    (top : ∀u : Tour n m G.blue,PairedRing (G:=G) u → ∀v,u.Out v → Covered D (Mask G u v)) :
    Has n (3*D-1) G.red := by
  by_cases pair : ∃y,c.Out y ∧ Picks D (Mask G c y) ∧ mate y<n
  · obtain ⟨y,hy,p,b⟩ := pair
    apply smaller_cap hy no width length large p (top c H)
    intro C a sw _ _
    apply top C _ a sw.1
    intro i hi
    rcases sw.2.2.2 _ ⟨i,hi,rfl⟩ with ⟨j,h,e⟩|e
    · rw [←e];exact H _ h
    rwa [e]
  apply lone_top hx no width length large many (top c H)
  intro u hu ne
  apply (pick_or_cover (D-1) _).resolve_left
  rw [show D-1+1=D by omega]
  intro p
  have bx : n≤mate x := Nat.le_of_not_gt (fun b => pair ⟨x,hx,many,b⟩)
  have bu : n≤mate u := Nat.le_of_not_gt (fun b => pair ⟨u,hu,p,b⟩)
  have := hx.1
  have := hu.1
  unfold mate at bx bu;split at bx <;> split at bu <;> omega
#check smaller_peak
#print axioms Track.smaller_cap
#print axioms Track.smaller_peak
end WildCycles.Track
