import TenthGlobal
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}


def Replaces (c C : Tour n m J.blue) (a x : Nat) : Prop :=
  C.Out a ∧ InTour C x ∧ (∀v,InTour c v → v≠a → InTour C v) ∧
  (∀v,InTour C v → InTour c v ∨ v=x)

theorem displace_zero (c : Tour n m J.blue) (hx : c.Out x)
    (lo : 2≤j) (hi : j+1<m) (l : J.blue x (c.v 0)) (r : J.blue x (c.v j))
    (join : J.blue (c.v 2) (c.v (j+1))) :
    ∃C : Tour n m J.blue, Replaces (J:=J) c C (c.v 1) x := by
  let f := fun t => if 2≤t ∧ t≤j then j+2-t else t
  have inv : ∀t,f (f t)=t := by intro t;unfold f;split <;> (try split) <;> omega
  have lt : ∀t,t<m → f t<m := by intro t ht;unfold f;split <;> omega
  have one : ∀t,f t=1 ↔ t=1 := by intro t;unfold f;split <;> omega
  let g := fun t => if t=1 then x else c.v (f t)
  have bd : ∀t,t<m → g t<n := by
    intro t ht;unfold g;split
    · exact hx.1
    exact c.bound _ (lt _ ht)
  have inj : ∀t u,t<m → u<m → g t=g u → t=u := by
    intro t u ht hu eq
    unfold g at eq
    split at eq <;> split at eq
    · omega
    · exact False.elim (hx.2 _ (lt _ hu) eq)
    · exact False.elim (hx.2 _ (lt _ ht) eq.symm)
    have h := congrArg f (c.simple _ _ (lt _ ht) (lt _ hu) eq)
    rwa [inv,inv] at h
  have head : g 0=c.v 0 := by simp [g,f]
  have next : g 1=x := by simp [g]
  have rev : ∀t,2≤t → t≤j → g t=c.v (j+2-t) := by
    intro t a b;unfold g f;rw [if_neg (by omega),if_pos ⟨a,b⟩]
  have tail : ∀t,j<t → g t=c.v t := by
    intro t a;unfold g f;rw [if_neg (by omega),if_neg (by omega)]
  have link : ∀t,t<m → J.blue (g t) (g (step m t)) := by
    intro t ht
    by_cases zero : t=0
    · subst t;rw [head,show step m 0=1 from if_pos (by omega),next];exact J.bsymm _ _ l
    by_cases first : t=1
    · subst t;rw [next,show step m 1=2 from if_pos (by omega),rev 2 (by omega) lo,Nat.add_sub_cancel]
      exact r
    by_cases small : t<j
    · rw [show step m t=t+1 from if_pos (by omega),rev t (by omega) (by omega),rev (t+1) (by omega) small]
      have h := c.link (j+2-(t+1)) (by omega)
      rw [show step m (j+2-(t+1))=j+2-t by unfold step;split <;> omega] at h
      exact J.bsymm _ _ h
    by_cases same : t=j
    · subst t;rw [show step m j=j+1 from if_pos hi,rev j lo (by omega),tail (j+1) (by omega),
        show j+2-j=2 by omega];exact join
    rw [tail t (by omega)]
    by_cases limit : t+1<m
    · rw [show step m t=t+1 from if_pos limit,tail (t+1) (by omega)]
      simpa only [step,if_pos limit] using c.link t ht
    rw [show step m t=0 from if_neg limit,head]
    simpa only [step,if_neg limit] using c.link t ht
  let C : Tour n m J.blue := ⟨g,c.long,bd,inj,link⟩
  refine ⟨C,⟨c.bound 1 (by omega),?_⟩,⟨1,by omega,next⟩,?_,?_⟩
  · intro t ht eq;change c.v 1=g t at eq
    unfold g at eq;split at eq
    · exact hx.2 _ (by omega) eq.symm
    have := (one t).mp (c.simple _ _ (lt _ ht) (by omega) eq.symm)
    contradiction
  · rintro _ ⟨t,ht,rfl⟩ ne
    have h : f t≠1 := fun e => ne (congrArg c.v ((one t).mp e))
    refine ⟨f t,lt _ ht,?_⟩
    change g (f t)=c.v t
    unfold g;rw [if_neg h,inv]
  rintro _ ⟨t,ht,rfl⟩
  change InTour c (g t) ∨ g t=x
  unfold g;split
  · exact .inr rfl
  exact .inl ⟨_,lt _ ht,rfl⟩

theorem displace (c : Tour n m J.blue) (hx : c.Out x) (stop : Stuck J c)
    (a : Mask J c x i) (b : Mask J c x j) (diff : i≠j)
    (join : J.blue (c.v (step m (step m i))) (c.v (step m j))) :
    ∃C : Tour n m J.blue, Replaces (J:=J) c C (c.v (step m i)) x := by
  have away : step m j≠i := fun e => no_next c stop hx b (by rw [e];exact a.2)
  have ahead : step m i≠j := fun e => no_next c stop hx a (by rw [e];exact b.2)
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
  have two : 2≤b0 := by
    have ne : b0≠1 := fun e => ahead (eq1.symm.trans (e ▸ rev))
    omega
  have eq2 : rotateAt m i 2=step m (step m i) := by
    have h := rot_step hi (j:=1) (by omega)
    rw [eq1,show step m 1 = 2 from if_pos (by omega)] at h
    exact h
  have left : J.blue x (U.v 0) := by change J.blue x (c.v (rotateAt m i 0));rw [eq0];exact a.2
  have right : J.blue x (U.v b0) := by change J.blue x (c.v (rotateAt m i b0));rw [rev];exact b.2
  have cross : J.blue (U.v 2) (U.v (b0+1)) := by
    change J.blue (c.v (rotateAt m i 2)) (c.v (rotateAt m i (b0+1)))
    rw [eq2,eqb];exact join
  obtain ⟨C,out,inside,keep,all⟩ := displace_zero U hx' two lim left right cross
  have ee : U.v 1=c.v (step m i) := congrArg c.v eq1
  rw [ee] at out keep
  refine ⟨C,out,inside,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩ ne
    apply keep _ _ ne
    let r := if i≤t then t-i else m+t-i
    have rev' : rotateAt m i r=t := by unfold rotateAt r;split <;> split <;> omega
    exact ⟨r,by unfold r;split <;> omega,congrArg c.v rev'⟩
  intro v hv
  rcases all v hv with ⟨t,ht,rfl⟩|eq
  · exact .inl ⟨_,rot_lt hi ht,rfl⟩
  exact .inr eq

#print axioms Degree.displace_zero
#print axioms Degree.displace
end WildCycles.Degree
