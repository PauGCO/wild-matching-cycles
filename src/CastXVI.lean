import FirstXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}

structure MatchTo (G : Game n) (J A : Nat → Prop) : Prop where
  hit : ∀z,J z → A (mate z) ∧ G.red (mate z) z

structure Used (A : Nat → Prop) (p l : List Nat) (a : Nat) : Prop where
  length : l.length=a
  simple : l.Nodup
  labels : ∀x∈l,A x ∧ mate x∈p

theorem Used.merge (left : Used A p s i) (right : Used A q t j)
    (simp0 : (p++q).Nodup) : Used A (p++q) (s++t) (i+j) := by
  refine ⟨by simp [left.length,right.length],List.nodup_append.mpr
    ⟨left.simple,right.simple,?_⟩,?_⟩
  · rintro x hx y hy rfl
    exact (List.nodup_append.mp simp0).2.2 _ (left.labels _ hx).2 _ (right.labels _ hy).2 rfl
  intro x hx
  rcases List.mem_append.mp hx with e|e
  · exact ⟨(left.labels _ e).1,List.mem_append.mpr (.inl (left.labels _ e).2)⟩
  exact ⟨(right.labels _ e).1,List.mem_append.mpr (.inr (right.labels _ e).2)⟩

theorem Used.shift (left : Used A p s i) (pe : p.Perm q) : Used A q s i :=
  ⟨left.length,left.simple,fun _ e => ⟨(left.labels _ e).1,pe.mem_iff.mp (left.labels _ e).2⟩⟩

theorem Rod.rightEnd (f : Rod G P V J p x y i j) (ma : MatchTo G J A) :
    ∃t z,Used A p t j ∧ (∀u∈t,mate u=y) ∧ Side A P z j ∧ Run (Link G) x (p++t) z := by
  have link : Run (Link G) x p y := by
    have r := f.walk
    clear f
    induction r with
    | one => exact .one _
    | push e _ ih => exact .push (fun _ => e.1) ih
  rcases f.right with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ⟨[],y,⟨rfl,by simp,by simp⟩,by simp,.inr ⟨h,rfl⟩,by simpa using link⟩
  obtain ⟨a,r⟩ := ma.hit _ h
  exact ⟨[mate y],mate y,⟨rfl,by simp,by simpa [mate_back,a] using f.walk.memR⟩,
    by simp [mate_back],.inl ⟨a,rfl⟩,link.concat (fun _ => G.rsymm _ _ r) (.one _)⟩

theorem Rod.place (f : Rod G P V J p x y i j) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z) :
    ∃l,Used A p l (i+j) ∧ Piece G A P (l++p) ((i:Int)+j-1) := by
  obtain ⟨t,z,h,rt,tip,run⟩ := f.rightEnd ma
  rcases f.left with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact ⟨t,by simpa using h,_,_,0,j,_,.inr ⟨a,rfl⟩,tip,run,List.perm_append_comm,by omega⟩
  obtain ⟨ha,r⟩ := ma.hit _ a
  refine ⟨mate x::t,⟨by simp [h.length];omega,List.nodup_cons.mpr ⟨?_,h.simple⟩,?_⟩,
    mate x,_,1,j,_,.inl ⟨ha,rfl⟩,tip,.push (fun _ => r) run,
    .cons _ List.perm_append_comm,by omega⟩
  · intro hx
    exact f.ne nd sep incl ((mate_back _).symm.trans (rt _ hx))
  intro u hu
  rcases List.mem_cons.mp hu with rfl|e
  · exact ⟨ha,by rw [mate_back];exact f.walk.memL⟩
  exact h.labels _ e

theorem Crew.place (f : Crew G P V J p b a c) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z) :
    ∃l,Used A p l a ∧ Lay G A P (l++p) ((a:Int)-b) := by
  induction f with
  | nil => exact ⟨[],⟨rfl,by simp,by simp⟩,by simpa using (Lay.empty (G:=G) (A:=A) (P:=P))⟩
  | @push p q x y i j b a c rod _ ih =>
    obtain ⟨l,h,side⟩ := rod.place ma (List.nodup_append.mp nd).1 sep incl
    obtain ⟨s,g,rest⟩ := ih (List.nodup_append.mp nd).2.1
    refine ⟨l++s,by rw [show a+i+j=i+j+a by omega];exact h.merge g nd,?_⟩
    rw [show (↑(a+i+j):Int)-↑(b+1)=(↑i+↑j-1)+(↑a-↑b) by omega]
    apply (rest.add side).move
    apply List.perm_iff_count.mpr;intro z;simp only [List.count_append];omega
  | perm _ pe ih =>
    obtain ⟨l,h,d⟩ := ih (pe.symm.nodup nd)
    exact ⟨l,h.shift pe,d.move (pe.append_left _)⟩

theorem Lead.place (f : Lead G P V J p b a c x j) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z) :
    ∃l,Used A p l a ∧ Loose G A P (l++p) ((a:Int)-b) x := by
  obtain ⟨q,r,y,B,D,pe,rod,crew,rfl,rfl⟩ := f
  have simple := pe.nodup nd
  obtain ⟨l,z,h,_,side,run⟩ := rod.rightEnd ma
  obtain ⟨s,g,rest⟩ := crew.place ma (List.nodup_append.mp simple).2.1 sep incl
  refine ⟨l++s,by rw [Nat.add_comm];exact (h.merge g simple).shift pe.symm,
    rod.left.base,_,_,_,_,_,side,run,rest,?_,by omega⟩
  apply List.Perm.trans _ (pe.symm.append_left _)
  apply List.perm_iff_count.mpr;intro z;simp only [List.count_append];omega

#print axioms Finish.Rod.place
#print axioms Finish.Crew.place
#print axioms Finish.Lead.place
end WildCycles.Finish
