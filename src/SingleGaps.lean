import Retreat
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Split.DFS
variable {n l r L h k d p u v w i j m s B z : Nat} {G : Game n} {a x f : Nat → Nat}

def Gap (G : Game n) (k u w : Nat) (x f : Nat → Nat) (i y : Nat) :=
  y<n ∧ ¬Used x k y ∧ y≠w ∧ (i+1=k → y=u) ∧ G.red (f i) y ∧ G.red y (f (step k i))

theorem gaps (S : State G l k a x) (space : B+2*k+1≤n)
    (hu : Free n l k a x u) (hv : Free n l k a x v) (hw : Free n l k a x w)
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (rf : Row (Used x k) k f) (p : Nat → Nat)
    (win : ∀i,i<k → Block G l B a (f i) (p i))
    (mon : ∀i j,i<j → j<k → p i≤p j) :
    ∃g,Row (fun _ => True) k g ∧ ∀i,i<k → Gap G k u w x f i (g i) := by
  let R := Gap G k u w x f
  let E := fun i => i+1=k ∨ (i+1<k ∧ p i<p (i+1))
  let lab := fun i => if i+1=k then u else if p i=0 then v else a (p i-1)
  have both : ∀i,i<k → ∀b,Free n l k a x b → G.red (f i) b ∧ G.red b (f (step k i)) :=
    fun i hi b h => ⟨S.dead _ (rf.mem _ hi) _ h,G.rsymm _ _ (S.dead _ (rf.mem _ (step_lt hi)) _ h)⟩
  have good : ∀i,i<k → E i → R i (lab i) := by
    intro i hi h
    unfold lab;split
    · exact ⟨hu.1,hu.2.1,uw,fun _ => rfl,both _ hi _ hu⟩
    split
    · exact ⟨hv.1,hv.2.1,vw,by intro;omega,both _ hi _ hv⟩
    have le := (win i hi).1
    have lt : p i-1<l := by omega
    obtain ⟨g,_⟩ := Or.resolve_left h (by assumption)
    refine ⟨S.stack.mem _ lt,S.sep _ ⟨_,lt,rfl⟩,fun e => hw.2.2 ⟨_,lt,e⟩,
      by intro;omega,(win i hi).2 _ lt (by omega),?_⟩
    rw [show step k i=i+1 by unfold step;rw [if_pos g]]
    exact G.rsymm _ _ ((win _ g).2 _ lt (by omega))
  have strict : ∀i j,i<j → j<k → E i → lab i≠lab j := by
    intro i j ij hj e
    obtain ⟨lt,less⟩ := Or.resolve_left e (by omega)
    have inc : p i<p j := by
      by_cases eq : i+1=j
      · rw [←eq];exact less
      have := mon (i+1) j (by omega) hj;omega
    have left := (win i (by omega)).1
    have right := (win j hj).1
    have small : p j-1<l := by omega
    unfold lab;rw [if_neg (by omega : ¬i+1=k)]
    by_cases zero : p i=0
    · rw [if_pos zero]
      split
      · exact Ne.symm uv
      rw [if_neg (by omega : ¬p j=0)]
      exact fun q => hv.2.2 ⟨_,small,q.symm⟩
    rw [if_neg zero]
    split
    · exact fun q => hu.2.2 ⟨p i-1,by omega,q⟩
    rw [if_neg (by omega : ¬p j=0)]
    intro eq
    have := S.stack.inj _ _ (by omega) small eq;omega
  apply finish_gaps R E lab good
  · intro i j hi hj ei ej eq
    by_cases lt : i<j
    · exact False.elim (strict i j lt hj ei eq)
    by_cases gt : j<i
    · exact False.elim (strict j i gt hi ej eq.symm)
    omega
  intro i hi ne
  have same : p i=p (step k i) := by
    unfold E at ne
    have lt : i+1<k := by omega
    have := mon i (i+1) (by omega) lt
    unfold step;rw [if_pos lt];omega
  let b := fun j => a (p i+j)
  let Y := fun t => t<n ∧ ¬((Used b B t ∨ Used x k t) ∨ t=w)
  have see : ∀j,j<k → p j=p i → ∀t,Y t → G.red (f j) t := by
    intro j hj eq t ht
    by_cases inStack : Used a l t
    · obtain ⟨o,ho,rfl⟩ := inStack
      apply (win j hj).2 _ ho
      apply Classical.byContradiction;intro bad
      exact ht.2 (.inl (.inl ⟨o-p i,by omega,by unfold b;rw [show p i+(o-p i)=o by omega]⟩))
    exact S.dead _ (rf.mem _ hj) _ ⟨ht.1,fun e => ht.2 (.inl (.inr e)),inStack⟩
  have all : Picks n (fun v => v<n) := ⟨id,fun _ h => h,fun _ _ _ _ e => e⟩
  have pool : Picks k Y := drop_set all (((used_cov b B).add (used_cov x k)).add (one_cover w)) (by omega)
  apply picks_mono pool (Nat.le_refl _)
  exact fun t ht => ⟨ht.1,fun e => ht.2 (.inl (.inr e)),fun e => ht.2 (.inr e),
    fun e => False.elim (ne (.inl e)),see i hi rfl _ ht,G.rsymm _ _ (see _ (step_lt hi) same.symm _ ht)⟩

theorem saved_cycle (S : State G l k a x) (old : Record G l k B a x)
    (hk : 2≤k) (reserve : l+k+3≤n) (space : B+2*k+1≤n) :
    Has n (2*k) G.red ∧ Has n (2*k+1) G.red := by
  have lab : ∀u,∃p,Used x k u → Block G l B a u p := by
    intro u
    by_cases h : Used x k u
    · obtain ⟨j,hj,rfl⟩ := h
      obtain ⟨p,hp⟩ := old j hj
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  let key := fun u => Classical.choose (lab u)
  have stock : Picks k (Used x k) := ⟨x,fun i hi => ⟨_,hi,rfl⟩,S.saved.inj⟩
  obtain ⟨f,rf,mono⟩ := ordered_row key stock
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw,edge⟩ := spare S reserve
  obtain ⟨g,rg,h⟩ := gaps S space hu hv hw uv uw vw rf (fun i => key (f i))
    (fun i hi => Classical.choose_spec (lab (f i)) (rf.mem i hi)) mono
  let Q := fun t => t<n ∧ ¬Used x k t ∧ t≠w
  have q : Row Q k g := ⟨fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1⟩,rg.inj⟩
  have bd : ∀t,Used x k t → t<n := by rintro _ ⟨i,hi,rfl⟩;exact S.saved.mem _ hi
  constructor
  · exact even_ring hk rf q (fun _ ht hy => hy.2.1 ht) bd (fun _ t => t.1)
      (fun i hi => (h i hi).2.2.2.2)
  let P := fun t => Used x k t ∨ t=w
  have rr : Row P (k+1) (snocAt f k w) := by
    refine ⟨?_,(snoc (rf.mapPred bd) hw.1 (by
      rintro ⟨j,hj,rfl⟩;exact hw.2.1 (rf.mem _ hj))).inj⟩
    intro i hi;unfold snocAt;split
    · exact .inl (rf.mem _ (by assumption))
    exact .inr rfl
  apply odd_ring hk rr q
  · rintro _ (t|rfl) hq
    · exact hq.2.1 t
    exact hq.2.2 rfl
  · rintro _ (t|rfl)
    · exact bd _ t
    exact hw.1
  · exact fun _ t => t.1
  · intro i hi
    obtain ⟨_,_,_,last,left,right⟩ := h i hi
    unfold snocAt;rw [if_pos hi]
    refine ⟨left,?_⟩
    unfold step at right
    split
    · rwa [if_pos (by assumption)] at right
    rw [last (by omega)];exact edge
  · rw [show snocAt f k w k=w by simp [snocAt],show snocAt f k w 0=f 0 by
      unfold snocAt;rw [if_pos (by omega)]]
    exact G.rsymm _ _ (S.dead _ (rf.mem _ (by omega)) _ hw)
end WildCycles.Split.DFS
