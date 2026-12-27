import LowXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Folds
open Split Critical Degree
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

theorem refund (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (top : ∀u,c.Out u → Covered D (Mask G c u))
    (out : m+k≤n) (hk : 2≤k)
    (wide : 2*D+d+3≤m) (long : D+k+d≤m) (pos : 2≤d)
    (enough : d≤r) (extra : D<r) (nr : ¬ Has n (2*k+d) G.red) : LocalCap G c x r := by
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
  obtain ⟨b,hb,hit⟩ := has_extra stock (missed hy (top _ hy)) extra
  have yb : G.red y b := Classical.byContradiction (fun h => hit ⟨old _ hb,h⟩)
  obtain ⟨u,hu,ne⟩ := has_extra stock (one_cover b) (by omega)
  obtain ⟨f,rf,first,last⟩ := ends_row (picks_mono stock enough (fun _ z => z)) pos hb hu (Ne.symm ne)
  have body : Arc G T d b u := by
    refine ⟨by omega,f,rf,fun i h => (old _ (rf.mem _ h)).bd,first,last,?_⟩
    intro i hi
    exact R.red _ _ (rf.mem i (by omega)).1 (rf.mem (i+1) hi).1
      (fun e => by have := rf.inj i (i+1) (by omega) hi e;omega)
  have fin : G.red u a := by
    obtain ⟨i,hi,e⟩ := hu.1
    rw [←e]
    exact G.rsymm _ _ (G.otherwise sw.1.1 (C.bound _ (step_lt hi.1)) (sw.1.2 _ (step_lt hi.1))
      (no_next C stop sw.1 hi))
  have sep : Sep T (fun v => v=a) := by
    rintro _ h rfl;exact sw.1.ne (in_after h.1) rfl
  have joined := body.join (Arc.one (G:=G) (P:=fun v => v=a) ha.bd rfl) sep fin
  obtain ⟨len,v,row,z⟩ := joined
  have path : Arc G (InTour c) (d+1) b a :=
    ⟨len,v,row.mapPred (by rintro _ (h|rfl);exact old _ h;exact ha),z⟩
  exact nr (close_gap c hx hy (Ne.symm yx) out hk top wide long path yb (G.rsymm _ _ xa))

theorem middle_cycle_free (hx : c.Out x) (no : ¬ Has n (m+1) G.blue)
    (p : Picks D (Mask G c x)) (top : ∀u,c.Out u → Covered D (Mask G c u))
    (out : m+k≤n) (hk : 2≤k)
    (wide : 2*D+d+3≤m) (long : D+k+d≤m) (pos : 2≤d) (lo : D≤d) (hi : d+2≤2*D)
    (space : 3*d+1≤m) : Has n (2*k+d) G.red := by
  apply Classical.byContradiction;intro nr
  have cap := refund (r:=(m-d-1)/2) hx no top out hk wide long pos (by omega) (by omega) nr
  exact nr (middle_local hx no p top cap (by omega) out hk lo hi wide long (by omega))

theorem small_closed (hs : 13≤s) (ht : s≤t) (sm : Small s t D)
    (lo : D≤doubles s t) : Closed s t D := by
  intro J bad peak
  obtain ⟨c,H,x,hx,p⟩ := peak.att
  have top := peak.top c H
  have nb : ¬ Has (target s t) (t-1+1) J.blue := by
    rw [show t-1+1=t by omega];exact bad.nb
  obtain ⟨size,hk,le,order,width⟩ := standard_sizes (by omega : 7≤s) ht
  have nr : ¬ Has (target s t) (2*bases s t+doubles s t) J.red := by rw [order];exact bad.nr
  have five : 5≤bases s t := by unfold bases target thirds;split <;> omega
  have pos : 3≤doubles s t := by unfold doubles bases target thirds;split <;> omega
  have two : 2≤D := by have v := peak.range.1;unfold allowance at v;omega
  by_cases low : 2*D≤doubles s t+1
  · exact nr (low_cycle H hx nb p top size five low two le width (by omega))
  unfold Small at sm
  have wide : 2*D+doubles s t+3≤t-1 := by omega
  have long : D+bases s t+doubles s t≤t-1 := by omega
  by_cases extra : 3*doubles s t+1≤t-1
  · exact nr (middle_cycle_free hx nb p top (by omega) hk wide long (by omega) lo (by omega) extra)
  have even : target s t%2=0 := by omega
  have cap : Cap J (t-1) D := by
    intro C
    apply peak.top
    intro i hi
    have := C.bound _ hi
    unfold mate;split <;> omega
  exact nr (middle_with_cap hx nb p top cap (Nat.le_refl _) (by omega) hk lo (by omega) wide long
    (by omega))

theorem small_done : SmallCase := fun _ _ _ hs ht _ h => small_closed hs ht h.1 h.2

#print axioms Folds.refund
#print axioms Folds.middle_cycle_free
#print axioms Folds.small_done
end WildCycles.Folds
