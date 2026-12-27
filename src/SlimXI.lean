import LinkXI
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}

variable {F : Nat → Prop} {e : Nat → Nat}

variable {B : Nat}

def Slim (G : Game n) (A V Q : Nat → Prop) (q w : Nat) :=
  ∃f a b z u i l B,Row Q q f ∧ a≠b ∧ z≠u ∧
    Arm G A V (f 0) a z i ∧ Arm G A V (f (q-1)) b u l ∧
    Covered B (Loose A V a b) ∧
      (B≤w+q ∨ (B≤w+q+1 ∧ 1≤i-1+(l-1)))


theorem slim_cost (scale : k+3=w+2*r) (eq : r=2)
    (rate : B≤w+q ∨ (B≤w+q+1 ∧ 1≤a))
    (alpha : a≤2) (pos : 1≤q) (order : j+a+q+r=k+1) (inc : i<j) :
    i≤k-q ∧ i+2≤w-a ∧ B<(k-q-i)*(w-a-i)+i := by
  have v : q+1≤w-a-i := by omega
  by_cases zero : a=0
  · have := Nat.mul_le_mul_right (w-a-i) (show 2≤k-q-i by omega)
    omega
  by_cases small : a=1
  · have := Nat.mul_le_mul_right (w-a-i) (show 3≤k-q-i by omega)
    omega
  have := Nat.mul_le_mul_right (w-a-i) (show 4≤k-q-i by omega)
  omega

theorem slim_finish
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (xc : Count k X) (qc : Count q Q) (qx : ∀u,Q u → X u)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (lim : k≤D) (large : 4≤D)
    (scale : k+3=w+2*r) (eq : r=2)
    (pos : 1≤q) (small : q<k)
    (rich : ∀x,X x → ¬Q x → ∀v,A v → G.red x v)
    (poor : ∀x y,Q x → Q y → x≠y → Common G V D x y)
    (ends : Slim G A V Q q w) : Has n (D+(2*k-r)) G.red := by
  have lo : 1≤r := by omega
  have slope : k+2≤D+r := by omega
  let P := fun u => X u ∧ ¬Q u
  have px : ∀u,P u → X u := fun _ h => h.1
  have pq : Sep P Q := fun _ t p => t.2 p
  have good : ∀x,P x → ∀v,A v → G.red x v := fun _ h => rich _ h.1 h.2
  have fullP : Count (k-q) P := (show Count (q+(k-q)) X by
      rw [show q+(k-q)=k by omega];exact xc).split qc qx
  have stock : ∀x,P x → Picks w (fun v => V v ∧ G.red x v) := by
    intro x h
    apply picks_mono (drop_set (p:=w) vc.1 (miss _ h.1) (by omega)) (Nat.le_refl _)
    exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨.inr t.1,u⟩)⟩
  obtain ⟨f,a,b,z,u,i,l,B,row,ab,zu,left,right,pool,rate⟩ := ends
  have ii : i=1 ∨ i=2 := left.2.2.imp And.left And.left
  have ll : l=1 ∨ l=2 := right.2.2.imp And.left And.left
  apply join_return R px qx pq pos (by omega : 2*q≤2*k-r+2) large row poor left right zu
  by_cases tall : k+q≤2*k-r
  · exact pool_path R ac pool fullP px left right ab good stock lim large pos tall lo slope
      (by omega) (fun _ _ ord inc => slim_cost scale eq rate (by omega) pos ord inc)
  exact finish_body R (picks_mono fullP.1 (by omega) (fun _ t => t)) px left right ab good lim
    (by omega) (by omega) (by omega) small


theorem many_ends
    (R : Regions G A V X D) (ac : Count D A) (vc : Count (D+w) V)
    (miss : ∀u,X u → Covered D (Missing G A V u))
    (only : ∀u v,A u → A v → u≠v → ¬G.blue u v)
    (large : 4≤D)
    (qc : Count q Q) (qx : ∀u,Q u → X u) (pos : 2≤q)
    (off : ∀u,A u → ¬V (mate u) → Q (mate u) ∧ G.red (mate u) u) :
    Slim G A V Q q w := by
  let Z := fun u => A u ∧ ¬V (mate u)
  have cost : Covered q Z := by
    apply restrict_cov (qc.2.map mate)
    exact fun u h => ⟨mate u,(off u h.1 h.2).1,mate_back _⟩
  rcases pick_or_cover 1 Z with two|one
  · obtain ⟨a,b,ha,hb,ab⟩ := two_points two (by omega)
    obtain ⟨x,xa⟩ := off a ha.1 ha.2
    obtain ⟨y,yb⟩ := off b hb.1 hb.2
    obtain ⟨f,row,left,right⟩ := ends_row qc.1 pos x y (fun e => ab (mate_inj e))
    obtain ⟨e,_,cap,pool⟩ := free_count ac vc cost
    have cheap : Covered (w+q) (Loose A V a b) := by
      apply restrict_cov (pool.2.weaken cap)
      rintro v ⟨h,no|t|t⟩
      · exact ⟨h,no⟩
      · exact False.elim (ha.2 (by rw [←t,mate_back];exact h))
      exact False.elim (hb.2 (by rw [←t,mate_back];exact h))
    refine ⟨f,a,b,a,b,1,1,_,row,ab,ab,?_,?_,cheap,.inl (by omega)⟩
    · rw [left];exact ⟨ha.1,xa,.inl ⟨rfl,rfl⟩⟩
    rw [right];exact ⟨hb.1,yb,.inl ⟨rfl,rfl⟩⟩
  rcases pick_or_cover 0 Z with sing|none
  · obtain ⟨a,ha⟩ := first_at sing (by omega)
    obtain ⟨x,xa⟩ := off a ha.1 ha.2
    obtain ⟨y,hy,ne⟩ := has_extra qc.1 (one_cover (mate a)) (by omega)
    obtain ⟨f,row,left,right⟩ := ends_row qc.1 pos x hy (Ne.symm ne)
    have trip : Picks 3 (fun b => A b ∧ V (mate b)) := by
      apply picks_mono (drop_set (p:=3) ac.1 one (by omega)) (Nat.le_refl _)
      exact fun _ t => ⟨t.1,Classical.byContradiction (fun u => t.2 ⟨t.1,u⟩)⟩
    obtain ⟨b,z,l,ba,arm,bz⟩ := arm_small R large trip (miss _ (qx _ hy)) a
    obtain ⟨e,_,cap,pool⟩ := free_count ac vc one
    have cheap : Covered (w+q) (Loose A V a b) := by
      apply restrict_cov ((pool.2.add (one_cover (mate b))).weaken (by omega : e+1≤w+q))
      rintro v ⟨h,no|t|t⟩
      · exact .inl ⟨h,no⟩
      · exact False.elim (ha.2 (by rw [←t,mate_back];exact h))
      exact .inr (by rw [←t,mate_back])
    refine ⟨f,a,b,a,z,1,l,_,row,ba.symm,?_,?_,?_,cheap,.inl (by omega)⟩
    · intro e
      rcases bz with h|h
      · exact ba (h.symm.trans e.symm)
      exact only _ _ arm.1 ha.1 ba (by
        have edge := (G.pair (R.ba _ arm.1) (by rw [←h,←e];exact R.ba _ ha.1) (has_mate b)).2
        rwa [←h,←e] at edge)
    · rw [left];exact ⟨ha.1,xa,.inl ⟨rfl,rfl⟩⟩
    rwa [right]
  obtain ⟨f,row,a,b,z,u,i,l,ab,zu,left,right⟩ :=
    choose_ends R only miss large qx qc.1 (by omega) (fun _ => qc.2) off
  exact ⟨f,a,b,z,u,i,l,_,row,ab,zu,left,right,lock_count ac vc none a b,.inl (by omega)⟩

#print axioms Track.many_ends
end WildCycles.Track
