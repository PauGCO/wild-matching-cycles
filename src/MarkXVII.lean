import ThirdXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

/-- An additional port at v represents the entire exceptional path. -/
def Plus (J : Nat → Prop) (v z : Nat) := J z ∨ z=v

theorem Rod.trim (r0 : Rod G P V (Plus J v) p x y i j)
    (left : x≠v) (right : y≠v) : Rod G P V J p x y i j := by
  refine ⟨?_,?_,r0.walk,r0.real⟩
  · exact r0.left.imp_right (fun h => ⟨h.1.resolve_right left,h.2⟩)
  exact r0.right.imp_right (fun h => ⟨h.1.resolve_right right,h.2⟩)

theorem Crew.trim (r0 : Crew G P V (Plus J v) p b a c)
    (off : v∉p) : Crew G P V J p b a c := by
  induction r0 with
  | nil => exact .nil
  | push rod _ ih =>
    simp only [List.mem_append,not_or] at off
    exact .push (rod.trim (fun e => off.1 (e ▸ rod.walk.memL))
      (fun e => off.1 (e ▸ rod.walk.memR))) (ih off.2)
  | perm _ pe ih => exact .perm (ih (fun e => off (pe.mem_iff.mp e))) pe

theorem Rod.lift (r0 : Rod G P V J p x y i j) (sub : ∀z,V z → U z)
    (inc : ∀z,J z → Y z) : Rod G P U Y p x y i j := by
  refine ⟨r0.left.imp_right (fun h => ⟨inc _ h.1,h.2⟩),
    r0.right.imp_right (fun h => ⟨inc _ h.1,h.2⟩),?_,r0.real⟩
  have rn := r0.walk
  clear r0
  induction rn with
  | one => exact .one _
  | push e _ ih =>
    exact .push ⟨e.1,e.2.imp (fun h => ⟨h.1,sub _ h.2⟩) (fun h => ⟨sub _ h.1,h.2⟩)⟩ ih

theorem Crew.lift (r0 : Crew G P V J p b a c) (sub : ∀z,V z → U z)
    (inc : ∀z,J z → Y z) : Crew G P U Y p b a c := by
  induction r0 with
  | nil => exact .nil
  | push rod _ ih => exact .push (rod.lift sub inc) ih
  | perm _ pe ih => exact .perm ih pe

theorem Lead.lift (r0 : Lead G P V J p b a c x j) (sub : ∀z,V z → U z)
    (inc : ∀z,J z → Y z) : Lead G P U Y p b a c x j := by
  obtain ⟨_,_,_,_,_,pe,rod,cr,e1,e2⟩ := r0
  exact ⟨_,_,_,_,_,pe,rod.lift sub inc,cr.lift sub inc,e1,e2⟩

/-- Absence of an ordinary realisation is enough to force the extra port. -/
theorem Rod.mark (rod : Rod G P V (Plus J v) p v y i j)
    (vv : V v) (ma : MatchTo G J Y) (sub : ∀u,Y u → A u)
    (sep : Sep P V) (incl : ∀u,J u → V u) (nd : p.Nodup) (arm : Arm G A P v q 1) :
    ∃l,Used Y p l j ∧ i=1 ∧ Piece G A P (l++p++q) j := by
  have ii : i=1 := (rod.left.resolve_left (fun h => sep _ h.1 vv)).2
  subst i
  have inv : ∀u,Plus J v u → V u := fun _ h => h.elim (incl _) (fun e => e.symm ▸ vv)
  obtain ⟨t,x,rfl,tail⟩ := rod.unpin sep inv
  have off := (List.nodup_cons.mp nd).1
  have first : G.red v x := by
    obtain ⟨w1,e0⟩ := tail.walk.head
    exact (rod.walk.successor (q:=[]) (u:=v) (v:=x) (s:=w1) (by simp [e0])).1
  have old := tail.trim (fun e => off (e ▸ tail.walk.memL)) (fun e => off (e ▸ tail.walk.memR))
  obtain ⟨l,z,h,_,side,run⟩ := old.rightEnd ma
  obtain ⟨u,w0,red,sy,wr⟩ := arm
  refine ⟨l,⟨h.length,h.simple,fun _ e => ⟨(h.labels _ e).1,.tail _ (h.labels _ e).2⟩⟩,
    rfl,w0,z,1,j,_,sy,side.wider sub,(wr.turn (flipLink G)).concat
      (x:=v) (fun _ => red) (.push (fun _ => first) run),?_,by omega⟩
  apply List.perm_iff_count.mpr
  intro i;simp only [List.count_append,List.count_reverse,List.count_cons];omega

theorem Crew.mark (cr : Crew G P V (Plus J v) p b a c)
    (vv : V v) (ma : MatchTo G J Y) (sub : ∀u,Y u → A u)
    (sep : Sep P V) (incl : ∀u,J u → V u) (nd : p.Nodup) (arm : Arm G A P v q 1)
    (must : ∀d,¬Crew G P V J p b a d) :
    ∃l i,Used Y p l i ∧ a=i+1 ∧ Lay G A P (l++p++q) ((a:Int)-b) := by
  by_cases mem : v∈p
  · obtain ⟨f0,g0,x,y,i,j,B,D,K,pe,m,rod,rest,rfl,rfl,rfl⟩ := cr.casesAt mem
    have full := pe.nodup nd
    obtain ⟨nf,ng,dis⟩ := List.nodup_append.mp full
    have base := rest.trim (fun e => dis _ m _ e rfl)
    obtain ⟨s0,hs,ls⟩ := base.place ma ng sep incl
    have h : ∃l i0,Used Y f0 l i0 ∧ i+j=i0+1 ∧ Piece G A P (l++f0++q) i0 := by
      by_cases eq : x=v
      · subst x
        obtain ⟨l,hl,e,t0⟩ := rod.mark vv ma sub sep incl nf arm
        exact ⟨l,j,hl,by omega,t0⟩
      by_cases eq2 : y=v
      · subst y
        have rev := List.reverse_perm f0
        obtain ⟨l,hl,e,t0⟩ := rod.back.mark vv ma sub sep incl (rev.symm.nodup nf) arm
        obtain ⟨_,_,_,_,_,cl,fr,rn,mv,d0⟩ := t0
        exact ⟨l,i,hl.shift rev,by omega,_,_,_,_,_,cl,fr,rn,
          mv.trans ((rev.append_left l).append_right q),d0⟩
      exact False.elim (must _ ((Crew.push (rod.trim eq eq2) base).perm pe.symm))
    obtain ⟨l,i0,used,ei,piece⟩ := h
    refine ⟨l++s0,i0+D,(used.merge hs full).shift pe.symm,by omega,?_⟩
    rw [show (↑(D+i+j):Int)-↑(B+1)=↑i0+(↑D-↑B) by omega]
    apply ((ls.wider sub).add piece).move
    apply List.perm_iff_count.mpr;intro u
    have := List.perm_iff_count.mp pe u
    simp only [List.count_append] at *;omega
  exact False.elim (must _ (cr.trim mem))

#print axioms Finish.Crew.mark
end WildCycles.Finish
