import NineXI
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Track
open Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

theorem keep_zero (c : Tour n m J.blue) (hx : c.Out x)
    (lo : 0<j) (hi : j+1<m) (l : J.blue x (c.v 0)) (r : J.blue x (c.v j)) :
    ∃f,Span (J:=J) c x (c.v 1) (c.v (j+1)) f ∧
        ∀u,u<m → u≠0 → u≠j → ∃i,i<m ∧
        ((f i=c.v u ∧ f (i+1)=c.v (step m u)) ∨
         (f i=c.v (step m u) ∧ f (i+1)=c.v u)) := by
  let ix := fun i => if i<j then i+1 else if i=j+1 then 0 else m+j+1-i
  let g := fun i => if i=j then x else c.v (ix i)
  have bd : ∀i,i≤m → i≠j → ix i<m := by
    intro i le ne;unfold ix;split <;> (try split) <;> omega
  have inv : ∀i,i≤m → i≠j →
      (i<j ∧ ix i=i+1) ∨ (i=j+1 ∧ ix i=0) ∨ (j+1<i ∧ ix i=m+j+1-i) := by
    intro i le ne;unfold ix;split <;> (try split) <;> omega
  have first : ∀i,i<j → g i=c.v (i+1) := by
    intro i h;unfold g ix;rw [if_neg (by omega),if_pos h]
  have next : g j=x := if_pos rfl
  have start : g (j+1)=c.v 0 := by
    unfold g ix;rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
  have tail : ∀i,j+1<i → g i=c.v (m+j+1-i) := by
    intro i h;unfold g ix;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have keep : ∀u,u<m → u≠0 → u≠j → ∃i,i<m ∧
        ((g i=c.v u ∧ g (i+1)=c.v (step m u)) ∨
         (g i=c.v (step m u) ∧ g (i+1)=c.v u)) := by
    intro u hu h0 hj
    by_cases sm : u<j
    · refine ⟨u-1,by omega,.inl ⟨?_,?_⟩⟩
      · rw [first _ (by omega),show u-1+1=u by omega]
      rw [first _ (by omega),show u-1+1=u by omega,show step m u=u+1 from if_pos (by omega)]
    refine ⟨m+j-u,by omega,.inr ⟨?_,?_⟩⟩
    · by_cases last : u+1=m
      · rw [show m+j-u=j+1 by omega,start,show step m u=0 from if_neg (by omega)]
      rw [tail _ (by omega),show m+j+1-(m+j-u)=u+1 by omega,show step m u=u+1 from if_pos (by omega)]
    rw [tail _ (by omega),show m+j+1-(m+j-u+1)=u by omega]
  refine ⟨g,⟨first 0 lo,?_,?_,?_,?_,?_⟩,keep⟩
  · rw [tail m hi,show m+j+1-m=j+1 by omega]
  · intro i le;unfold g;split
    · exact .inr rfl
    exact .inl ⟨_,bd i le (by assumption),rfl⟩
  · intro i le;unfold g;split
    · exact hx.1
    exact c.bound _ (bd i le (by assumption))
  · intro i k a b eq
    by_cases h : i=j
    · by_cases s : k=j
      · omega
      rw [h,next] at eq
      exact False.elim (hx.2 _ (bd k b s) (eq.trans (if_neg s)))
    by_cases s : k=j
    · rw [s,next] at eq
      exact False.elim (hx.2 _ (bd i a h) (eq.symm.trans (if_neg h)))
    unfold g at eq;rw [if_neg h,if_neg s] at eq
    have := c.simple _ _ (bd i a h) (bd k b s) eq
    have l1 := inv i a h
    have l2 := inv k b s
    omega
  intro i le
  by_cases a : i+1<j
  · rw [first i (by omega),first (i+1) a]
    have h := c.link (i+1) (by omega)
    rw [show step m (i+1)=i+1+1 from if_pos (by omega)] at h
    exact h
  by_cases b : i+1=j
  · rw [first i (by omega),b,next];exact J.bsymm _ _ r
  by_cases d : i=j
  · rw [d,next,start];exact l
  rw [tail (i+1) (by omega)]
  by_cases q : i=j+1
  · rw [q,start,show m+j+1-(j+1+1)=m-1 by omega]
    have h := c.link (m-1) (by omega)
    rw [show step m (m-1)=0 from if_neg (by omega)] at h
    exact J.bsymm _ _ h
  rw [tail i (by omega)]
  have h := c.link (m+j+1-(i+1)) (by omega)
  rw [show step m (m+j+1-(i+1))=m+j+1-i by unfold step;split <;> omega] at h
  exact J.bsymm _ _ h

theorem saved_edge {u : Nat} (c : Tour n m J.blue) (hx : c.Out x)
    (no : ¬ Has n (m+1) J.blue) (a : Mask J c x i) (b : Mask J c x j) (diff : i≠j)
    (hu : u<m) (off : ¬Mask J c x u) :
    ∃a v,(a=c.v (step m i) ∨ a=c.v (step m j)) ∧ (v=c.v u ∨ v=c.v (step m u)) ∧ J.red a v ∧ ¬J.blue a v := by
  have stop : Stuck J c := fun ⟨V,_⟩ => no ⟨V⟩
  have away : step m j≠i := fun e => no_next c stop hx b (by rw [e];exact a.2)
  have hi := a.1
  have hj := b.1
  have ml := c.long
  let b0 := if i ≤ j then j-i else m+j-i
  have rev : rotateAt m i b0 = j := by
    unfold rotateAt b0
    split <;> split <;> omega
  have lim : b0+1 < m := by
    unfold step at away
    unfold b0
    split at away <;> split <;> omega
  have pos : 0 < b0 := by unfold b0; split <;> omega
  have eq0 : rotateAt m i 0 = i := by unfold rotateAt; split <;> omega
  have eq1 : rotateAt m i 1 = step m i := by
    have h := rot_step hi (j:=0) (by omega)
    rw [eq0,show step m 0 = 1 from if_pos (by omega)] at h
    exact h
  have eqb : rotateAt m i (b0+1) = step m j := by
    have h := rot_step hi (j:=b0) (by omega)
    rw [rev,show step m b0 = b0+1 from if_pos lim] at h
    exact h
  let U := c.shift hi
  have hx' : U.Out x := ⟨hx.1,fun r hr => hx.2 _ (rot_lt hi hr)⟩
  have left : J.blue x (U.v 0) := by change J.blue x (c.v (rotateAt m i 0));rw [eq0];exact a.2
  have right : J.blue x (U.v b0) := by change J.blue x (c.v (rotateAt m i b0));rw [rev];exact b.2
  obtain ⟨f,path,kept⟩ := keep_zero U hx' pos lim left right
  have eqA : U.v 1=c.v (step m i) := congrArg c.v eq1
  have eqB : U.v (b0+1)=c.v (step m j) := congrArg c.v eqb
  rw [eqA,eqB] at path

  let t := if i≤u then u-i else m+u-i
  have rot : rotateAt m i t=u := by unfold rotateAt t;split <;> split <;> omega
  have here : U.v t=c.v u := congrArg c.v rot
  have ht : t<m := by unfold t;split <;> omega
  have there : U.v (step m t)=c.v (step m u) := by
    change c.v (rotateAt m i (step m t))=_
    rw [rot_step hi ht,rot]
  have z0 : t≠0 := by intro e;rw [e,eq0] at rot;exact off (rot ▸ a)
  have z1 : t≠b0 := by intro e;rw [e,rev] at rot;exact off (rot ▸ b)
  obtain ⟨l,hl,e⟩ := kept t ht z0 z1
  rw [here,there] at e
  have v1 : f l=c.v u ∨ f l=c.v (step m u) := e.imp And.left And.left
  have v2 : f (l+1)=c.v u ∨ f (l+1)=c.v (step m u) := e.symm.imp And.right And.right
  by_cases blue : J.blue (c.v (step m i)) (f (l+1))
  · refine ⟨_,_,.inr rfl,v1,J.otherwise (c.bound _ (step_lt hj)) (path.bd _ (by omega)) ?_ ?_,?_⟩
    · intro eq;have := path.inj m l (by omega) (by omega) (path.dst.trans eq);omega
    all_goals exact fun h => no (close_span path hl blue (J.bsymm _ _ h))
  refine ⟨_,_,.inl rfl,v2,J.otherwise (c.bound _ (step_lt hi)) (path.bd _ (by omega)) ?_ blue,blue⟩
  intro eq;have := path.inj 0 (l+1) (by omega) (by omega) (path.src.trans eq);omega

#print axioms Track.saved_edge
end WildCycles.Track
