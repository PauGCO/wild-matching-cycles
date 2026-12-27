import RodXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e t r w : Nat} {G : Game n}
  {p q s h : List Nat} {P V J : Nat → Prop}

/-- Extraction of a free end. j describes the opposite end of the same path. -/
def Lead (G : Game n) (P V J : Nat → Prop) (p : List Nat) (b a c x j : Nat) :=
  ∃f g y B D,p.Perm (f++g) ∧ Rod G P V J f x y 0 j ∧ Crew G P V J g B D c ∧
    b=B+1 ∧ a=D+j

theorem Lead.move (l : Lead G P V J p b a c x j) (pe : p.Perm q) :
    Lead G P V J q b a c x j := by
  obtain ⟨_,_,_,_,_,h,t,g,h1,h2⟩ := l
  exact ⟨_,_,_,_,_,pe.symm.trans h,t,g,h1,h2⟩

theorem Lead.info (l : Lead G P V J p b a c x j) :
    Crew G P V J p b a c ∧ P x ∧ x∈p ∧ j≤1 := by
  obtain ⟨f,g,y,B,D,pe,r,s,rfl,rfl⟩ := l
  refine ⟨?_,r.left.base,pe.mem_iff.mpr (List.mem_append.mpr (.inl r.walk.memL)),r.right.lim⟩
  exact Crew.perm (by simpa using Crew.push r s) pe.symm

theorem Lead.more (l : Lead G P V J p b a c x j) (t : Rod G P V J q u v f g) :
    Lead G P V J (q++p) (b+1) (a+f+g) (c+min f g) x j := by
  obtain ⟨p1,p2,_,_,_,pe,r,s,h1,h2⟩ := l
  exact ⟨_,_,_,_,_,(pe.append_left q).trans (List.perm_append_comm_assoc q p1 p2),r,.push t s,
    by omega,by omega⟩

theorem Lead.install (l : Lead G P V J p b a c x j)
    (vz : V z) (jz : J z) (hit : G.red x z) :
    ∃C,Crew G P V J (z::p) b (a+1) C := by
  obtain ⟨f,g,_,_,_,pe,t,h,rfl,rfl⟩ := l
  have step := Crew.push (t.pin vz jz hit) h
  rw [Nat.add_right_comm _ 1 j] at step
  exact ⟨_,step.perm (.cons _ pe.symm)⟩

theorem Lead.splice (l : Lead G P V J p b a c x j) (t : Rod G P V J q u v 0 i)
    (vz : V z) (hit : G.red x z) (hu : G.red u z) :
    ∃C,Crew G P V J (z::(q++p)) b (a+i) C := by
  obtain ⟨f,g,_,_,_,pe,r,h,rfl,rfl⟩ := l
  refine ⟨_,(Crew.push (r.splice t vz hit hu) h).perm ?_⟩
  apply List.perm_iff_count.mpr;intro w
  have eq := List.perm_iff_count.mp pe w
  simp only [List.count_cons,List.count_append,List.count_reverse] at *
  omega

theorem Crew.bare (t : Crew G P V J p b a c) (more : a<b+c) :
    ∃x,Lead G P V J p b a c x 0 := by
  obtain ⟨f,g,x,y,B,D,K,w,h0,h1,q1,q2,q3⟩ := t.extract (i:=0) (.inl ⟨rfl,more⟩)
  exact ⟨x,_,_,_,_,_,w,h0,by simpa [q3] using h1,q1,by omega⟩

/-- Detach the first cap of a double and transfer it to a free path. -/
theorem move_cap (openp : Rod G P V J p x y 0 0) (dual : Rod G P V J q u v 1 1)
    (rest : Crew G P V J s b a c) (sep : Sep P V) (incl : ∀z,J z → V z)
    (hit : G.red x u) : Crew G P V J (p++(q++s)) (b+2) (a+2) c := by
  have start := openp.pin (incl _ dual.left.cap) dual.left.cap hit
  obtain ⟨l,w,rfl,t⟩ := dual.unpin sep incl
  have good := Crew.push start (Crew.push t rest)
  simp only [Nat.zero_min,Nat.min_zero,Nat.add_zero] at good
  apply good.perm
  apply List.perm_iff_count.mpr;intro i;simp only [List.count_cons,List.count_append];omega

/-- Two distinct spent positions are missed by the given loose end. No
count of all positions on double paths is required. -/
theorem Lead.misses (l : Lead G P V J p b a c x 0) (pos : 0<c)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z)
    (minimal : ∀d,Crew G P V J p b a d → c≤d) :
    ∃u v,u∈p ∧ v∈p ∧ J u ∧ J v ∧ u≠v ∧ ¬G.red x u ∧ ¬G.red x v := by
  obtain ⟨f,g,y,B,D,pe,r,h,rfl,rfl⟩ := l
  obtain ⟨w,z,u,v,B',D',K,e,dual,rest,eq1,eq2,eq3⟩ :=
    h.extract (i:=1) (.inr ⟨rfl,pos⟩)
  have fwd := pe.trans (e.append_left _)
  have sub : ∀t∈w,t∈p :=
    fun t a => fwd.mem_iff.mpr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl a))))
  have sim := (List.nodup_append.mp (List.nodup_append.mp (fwd.nodup nd)).2.1).1
  refine ⟨u,v,sub _ dual.walk.memL,sub _ dual.walk.memR,dual.left.cap,dual.right.cap,
    dual.ne sim sep incl,?_,?_⟩
  · intro hit
    have d := (move_cap r dual rest sep incl hit).perm fwd.symm
    rw [show B'+2=B+1 by omega,show D'+2=a by omega] at d
    have := minimal _ d;omega
  intro hit
  have rev := (List.reverse_perm w).append_right z
  have d := (move_cap r dual.back rest sep incl hit).perm ((rev.append_left f).trans fwd.symm)
  rw [show B'+2=B+1 by omega,show D'+2=a by omega] at d
  have := minimal _ d;omega

#print axioms Finish.Lead.install
#print axioms Finish.Lead.splice
#print axioms Finish.move_cap
#print axioms Finish.Lead.misses
end WildCycles.Finish
