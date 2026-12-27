import EndpointPath
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

theorem span_zero (c : Tour n m J.blue) (hx : c.Out x)
    (lo : 0<j) (hi : j+1<m) (l : J.blue x (c.v 0)) (r : J.blue x (c.v j)) :
    ∃f,Span (J:=J) c x (c.v 1) (c.v (j+1)) f := by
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
  refine ⟨g,first 0 lo,?_,?_,?_,?_,?_⟩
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

theorem clique_sum (c : Tour n m J.blue) (hx : c.Out x)
    (no : ¬ Has n (m+1) J.blue) (a : Mask J c x i) (b : Mask J c x j) (diff : i≠j)
    (left_bound : Covered r (Pure J c (c.v (step m i))))
    (right_bound : Covered s (Pure J c (c.v (step m j)))) :
    m≤r+s+2 := by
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
  obtain ⟨f,path⟩ := span_zero U hx' pos lim left right
  have eqA : U.v 1=c.v (step m i) := congrArg c.v eq1
  have eqB : U.v (b0+1)=c.v (step m j) := congrArg c.v eqb
  rw [eqA,eqB] at path
  have incl : ∀a v,Pure J U a v → Pure J c a v := by
    rintro a _ ⟨⟨u,hu,rfl⟩,e⟩
    exact ⟨⟨_,rot_lt hi hu,rfl⟩,e⟩
  exact span_count path no (restrict_cov left_bound (incl _)) (restrict_cov right_bound (incl _))

theorem at_most_one_low (c : Tour n m J.blue) (hx : c.Out x)
    (no : ¬ Has n (m+1) J.blue) (a : Mask J c x i) (b : Mask J c x j) (diff : i≠j)
    (low : Covered ((m-1)/2-1) (Pure J c (c.v (step m i)))) :
    Picks ((m-1)/2) (Pure J c (c.v (step m j))) := by
  have base := c.long
  rcases pick_or_cover ((m-1)/2-1) (Pure J c (c.v (step m j))) with many|few
  · rwa [show (m-1)/2-1+1=(m-1)/2 by omega] at many
  have := clique_sum c hx no a b diff low few
  omega

#print axioms Degree.span_zero
#print axioms Degree.clique_sum
#print axioms Degree.at_most_one_low
end WildCycles.Degree
