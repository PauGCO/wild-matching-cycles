import ArrestXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem first_arms (rf : Row X (j+1) f) (rg : Row U j g) (edges : Links G j f g)
    (ha : X a) (free : ¬ Used f (j+1) a)
    (size : Picks (2*D) U) (cap : ∀u,X u → Covered D (Avoid G U u))
    (endstep : j+1=D) (hj : 3≤j) (touch : ∃i,i<j ∧ G.red a (g i))
    (bad : ¬AP G X U (j+1) (f 0) (f j)) :
    ∃v w, Used g j v ∧ Used g j w ∧ v≠w ∧ G.red (f 0) v ∧ G.red a w := by
  apply Classical.byContradiction;intro no
  have t := (edges 0 (by omega)).1
  have same : ∀v,Used g j v → G.red a v → g 0=v :=
    fun v h e => Classical.byContradiction (fun q => no ⟨_,_,⟨0,by omega,rfl⟩,h,q,t,e⟩)
  obtain ⟨i,hi,ci⟩ := touch
  have e0 : G.red a (g 0) := by rw [same _ ⟨i,hi,rfl⟩ ci];exact ci
  have none : ∀v,Used g j v → G.red (f 0) v → v=g 0 :=
    fun v h e => Classical.byContradiction (fun q => no ⟨_,_,h,⟨0,by omega,rfl⟩,q,e,e0⟩)
  let T := fun v => Used g j v ∧ ¬v=g 0
  have old : Picks (j-1) T := drop_set (used_picks rg) (one_cover (g 0)) (by omega)
  have joined : Picks (2*D-(D+1)) (Fresh G U g j (f 0)) := by
    apply picks_mono (drop_set (p:=2*D-(D+1)) size ((cap _ (rf.mem 0 (by omega))).add
      (one_cover (g 0))) (by omega)) (Nat.le_refl _)
    intro v h
    have red := Classical.byContradiction (fun r : ¬G.red (f 0) v => h.2 (.inl ⟨h.1,r⟩))
    exact ⟨h.1,red,fun y => h.2 (.inr (none _ y red))⟩
  have lacks : ∀v,T v → Avoid G U a v := by
    rintro _ ⟨⟨l,hl,rfl⟩,ne⟩
    exact ⟨rg.mem _ hl,fun q => ne (same _ ⟨l,hl,rfl⟩ q).symm⟩
  have sum := picks_join (W:=Avoid G U a) old joined (fun _ q r => r.2.2 q.1) lacks
    (fun _ h => ⟨h.1,(Split.incompatible rf rg edges ha free bad (by omega) e0 h).1⟩)
  have := count_le sum (cap _ ha);omega

theorem front_two (picks : Picks j P) (hj : 2≤j) (hx : P x) (hy : P y) (xy : x≠y) :
    ∃F,Row P j F ∧ F 0=x ∧ F 1=y := by
  obtain ⟨f,rf,st,last⟩ := ends_row picks hj hx hy xy
  have ev : Row P j (reverseV f 1 j) := rf.reversal (by omega)
  refine ⟨_,ev,by simp [reverseV,st],?_⟩
  unfold reverseV
  rw [if_pos (by omega),show 1+j-1-1=j-1 by omega,last]

theorem fresh_finish (rf : Row X (j+1) f) (rg : Row U j g)
    (ha : X a) (free : ¬ Used f (j+1) a) (hj : 3≤j)
    (touch : ∃v w, Used g j v ∧ Used g j w ∧ v≠w ∧ G.red (f 0) v ∧ G.red a w)
    (all : ∀u,Used f (j+1) u → u≠f 0 → ∀v,Used g j v → G.red u v)
    (xold : Used f (j+1) x) (yold : Used f (j+1) y)
    (nx : x≠f 0) (ny : y≠f 0) (ne : x≠y)
    (hz : U z) (fz : ¬ Used g j z) (xz : G.red x z) (yz : G.red y z) :
    AP G X U (j+1) (f 0) a := by
  let T := fun u => Used f (j+1) u ∧ u≠f 0
  have stock : Picks j T := drop_set (used_picks rf) (one_cover (f 0)) (by omega)
  obtain ⟨p,rp,px,py⟩ := ends_row stock (by omega) ⟨xold,nx⟩ ⟨yold,ny⟩ ne
  have inside : ∀t,t<j → X (p t) := by
    intro t ht;obtain ⟨i,hi,e⟩ := (rp.mem _ ht).1;rw [←e];exact rf.mem _ hi
  have r : Row X j p := ⟨inside,rp.inj⟩
  have rr := r.insertV (i:=0) (by omega) (rf.mem 0 (by omega))
    (by rintro ⟨t,ht,e⟩;exact (rp.mem _ ht).2 e)
  let F := insertV p 0 (f 0)
  have eq : F 0=f 0 := rfl
  have later : ∀i,0<i → i≤j → T (F i) := by
    intro i hi le;unfold F insertV;rw [if_neg (by omega),if_neg (by omega)]
    exact rp.mem _ (by omega)
  have vacant : ¬Used F (j+1) a := by
    rintro ⟨t,ht,rfl⟩
    by_cases q : t=0
    · subst t;exact free ⟨0,by omega,rfl⟩
    exact free (later t (by omega) (by omega)).1
  obtain ⟨v,w,hv,hw,vw,sv,aw⟩ := touch
  obtain ⟨q,rq,q0,q1⟩ := front_two (used_picks rg) (by omega) hv hw vw
  have qr : Row U j q := by
    apply rq.mapPred
    rintro _ ⟨i,hi,rfl⟩;exact rg.mem _ hi
  have turn : ∀l t,0<l → l≤j → t<j → G.red (F l) (q t) :=
    fun l t h b c => all _ (later _ h b).1 (later _ h b).2 _ (rq.mem _ c)
  have links : Links G j F q := by
    intro l hl
    refine ⟨?_,G.rsymm _ _ (turn _ _ (by omega) (by omega) hl)⟩
    by_cases e : l=0
    · rw [e,q0,eq];exact sv
    exact turn _ _ (by omega) (by omega) hl
  have endF : F j=y := by unfold F insertV;rw [if_neg (by omega),if_neg (by omega),py]
  have front : F 1=x := by simpa [F,insertV] using px
  have safe : ¬Used q j z := by rintro ⟨i,hi,rfl⟩;exact fz (rq.mem _ hi)
  exact to_end (f:=F) rr qr links (i:=1) (by omega) ha vacant hz safe
    (by rw [front];exact xz) (by rw [q1];exact aw) (by rw [endF];exact yz)

#print axioms Track.first_arms
#print axioms Track.fresh_finish
end WildCycles.Track
