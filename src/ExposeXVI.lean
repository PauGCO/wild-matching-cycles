import TransferXVI
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e t r w : Nat} {G : Game n}
  {p q s h : List Nat} {P V J : Nat → Prop}

theorem Tip.force (tip : Tip P J x j) (sep : Sep P V) (incl : ∀z,J z → V z)
    (base : P x) : j=0 := by
  rcases tip with h|h
  · exact h.2
  exact False.elim (sep _ base (incl _ h.1))

theorem Rod.sees (t : Rod G P V J p a b i j) (sep : Sep P V)
    (px : P x) (py : P y) (all : ∀v∈p,V v → G.red x v) :
    ∀l z r,p=l++y::z::r → Alt G P V x z := by
  intro l z r eq
  have adj := t.walk.successor eq
  have vz := (adj.2.resolve_right (fun h => sep _ py h.1)).2
  exact ⟨all _ (by rw [eq];simp) vz,.inl ⟨px,vz⟩⟩

/-- Move a free end to any specified ordinary vertex. When the donor path
was unattached, the number of double paths does not increase. -/
theorem Lead.expose (l : Lead G P V J p b a c x j) (nd : p.Nodup)
    (sep : Sep P V) (incl : ∀z,J z → V z) (all : ∀v∈p,V v → G.red x v)
    (hy : y∈p) (py : P y) :
    ∃d i,Lead G P V J p b a d y i ∧ (j=0 → d≤c) := by
  obtain ⟨f,g,t,B,D,pe,r,h,eq1,eq2⟩ := l
  obtain ⟨nf,ng,dis⟩ := List.nodup_append.mp (pe.nodup nd)
  rcases List.mem_append.mp (pe.mem_iff.mp hy) with lf|lg
  · by_cases same : y=t
    · subst t
      have j0 := r.right.force sep incl py
      subst j
      refine ⟨c,0,⟨_,_,_,_,_,?_,r.back,h,eq1,eq2⟩,by omega⟩
      exact pe.trans ((List.reverse_perm _).symm.append_right _)
    have reach := r.sees sep r.left.base py (fun v a =>
      all v (pe.mem_iff.mpr (List.mem_append.mpr (.inl a))))
    obtain ⟨f',walk,eq,_⟩ := expose_same (alt_symm G P V) r.walk nf lf same reach
    have rr : Rod G P V J f' y t 0 j :=
      ⟨.inl ⟨py,rfl⟩,r.right,walk,_,walk.memL,py⟩
    exact ⟨c,j,⟨_,_,_,_,_,pe.trans (eq.symm.append_right _),rr,h,eq1,eq2⟩,by omega⟩
  obtain ⟨k,w,u,v,i,d,B',D',K,e,km,other,rest,z1,z2,z3⟩ := h.casesAt lg
  have full := pe.trans (e.append_left _)
  by_cases same : y=v
  · subst v
    have d0 := other.right.force sep incl py
    subst d
    have rev := full.trans (List.perm_append_comm_assoc _ _ _)
    have e2 := rev.trans ((List.reverse_perm k).symm.append_right _)
    refine ⟨_,i,⟨_,_,_,_,_,e2,other.back,.push r rest,by omega,by omega⟩,by omega⟩
  have sk : (f.reverse++k).Nodup := by
    have old := full.nodup nd
    rw [←List.append_assoc] at old
    exact ((List.reverse_perm f).symm.append_right k).nodup (List.nodup_append.mp old).1
  have reach := other.sees sep r.left.base py
    (fun z hz => all z (full.mem_iff.mpr (by simp [hz])))
  obtain ⟨head,z,tail,eq0,front,back,_⟩ := other.walk.cut km same
  have run := r.back.walk.concat (reach _ _ _ eq0) back
  have rr : Rod G P V J (f.reverse++z::tail) t v j d := ⟨r.right,other.right,run,
     x,List.mem_append.mpr (.inl r.back.walk.memR),r.left.base⟩
  have rr' : Rod G P V J (head++[y]).reverse y u 0 i :=
    ⟨.inl ⟨py,rfl⟩,other.left,front.turn (alt_symm G P V),
      y,by simp,py⟩
  refine ⟨_,i,⟨_,_,_,_,_,?_,rr',.push rr rest,by omega,by omega⟩,by omega⟩
  apply List.perm_iff_count.mpr
  intro z
  have e1 := List.perm_iff_count.mp full z
  rw [eq0] at e1
  simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil] at *
  omega

#print axioms Finish.Lead.expose
end WildCycles.Finish
