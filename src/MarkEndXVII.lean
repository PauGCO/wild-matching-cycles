import MarkXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

theorem Lead.mark (cr : Lead G P V (Plus J v) p b a c x j)
    (vv : V v) (ma : MatchTo G J Y) (sub : ∀u,Y u → A u)
    (sep : Sep P V) (incl : ∀u,J u → V u) (nd : p.Nodup) (arm : Arm G A P v q 1)
    (must : ∀d,¬Crew G P V J p b a d) :
    ∃l i,Used Y p l i ∧ a=i+1 ∧ Loose G A P (l++p++q) ((a:Int)-b) x := by
  obtain ⟨f0,g0,y,B,D,pe,rod,rest,rfl,rfl⟩ := cr
  have full := pe.nodup nd
  obtain ⟨nf,ng,dis⟩ := List.nodup_append.mp full
  have px := rod.left.base
  by_cases eq : y=v
  · subst y
    have lj : j=1 := (rod.right.resolve_left (fun h => sep _ h.1 vv)).2
    subst j
    have old := rest.trim (fun e => dis _ rod.walk.memR _ e rfl)
    obtain ⟨l,u,g1⟩ := old.place ma ng sep incl
    obtain ⟨w0,y0,red,sy,run⟩ := arm
    have link : Run (Link G) x f0 v := by
      have aux : ∀{u w0 l}, Run (Alt G P V) u l w0 → Run (Link G) u l w0 := by
        intro u w1 t1 r0
        induction r0 with
        | one => exact .one _
        | push e _ ih => exact .push (fun _ => e.1) ih
      exact aux rod.walk
    have lab : Used Y p l D := by
      refine Used.shift (p:=f0++g0) ⟨u.length,u.simple,?_⟩ pe.symm
      exact fun _ e => ⟨(u.labels _ e).1,List.mem_append.mpr (.inr (u.labels _ e).2)⟩
    refine ⟨l,D,lab,rfl,px,_,_,_,_,_,sy,link.concat (fun _ => G.rsymm _ _ red) run,
      g1.wider sub,?_,by omega⟩
    apply List.perm_iff_count.mpr;intro z
    have := List.perm_iff_count.mp pe z
    simp only [List.count_append] at *;omega
  have h := rod.trim (fun e => sep _ px (e.symm ▸ vv)) eq
  have need : ∀d,¬Crew G P V J g0 B D d := by
    intro d0 normal
    exact must _ ((Crew.push h normal).perm pe.symm)
  obtain ⟨l,i,us,e,lay⟩ := rest.mark vv ma sub sep incl ng arm need
  obtain ⟨t,z,ut,_,side,run⟩ := h.rightEnd ma
  refine ⟨t++l,j+i,(ut.merge us full).shift pe.symm,by omega,px,_,_,_,_,_,
    side.wider sub,run,lay,?_,by omega⟩
  apply List.perm_iff_count.mpr;intro w0
  have := List.perm_iff_count.mp pe w0
  simp only [List.count_append] at *;omega

/-- Attach all remaining ordinary anchors after expanding the marked end. -/
theorem Crew.marked (cr : Crew G P V (Plus J v) p b a c)
    (vv : V v) (ma : MatchTo G J Y) (sub : ∀u,Y u → A u)
    (sep : Sep P V) (incl : ∀u,J u → V u) (nd : p.Nodup) (arm : Arm G A P v q 1)
    (must : ∀d,¬Crew G P V J p b a d) (al : FullList Y s D) :
    Lay G A P (s++p++q) ((D:Int)-b+1) ∧
    ∀z,(J z ∧ z∉p ∨ ∃x j i,Lead G P V (Plus J v) p b a i x j ∧ G.red x z) →
      Receives G A P (s++p++q) ((D:Int)-b) z := by
  obtain ⟨t,i,h,eq,lay⟩ := cr.mark vv ma sub sep incl nd arm must
  obtain ⟨l,pe,len,mem⟩ := h.split al
  constructor
  · rw [show (D:Int)-b+1=(↑a-↑b)+(l.length:Int) by omega]
    apply (lay.both (anchors G P (fun _ e => sub _ (mem _ e)))).move
    apply List.perm_iff_count.mpr;intro w0
    have := List.perm_iff_count.mp pe w0
    simp only [List.count_append] at *;omega
  intro z hz
  rcases hz with ⟨jz,off⟩|⟨x,j,i0,lead,hit⟩
  · obtain ⟨u,red⟩ := ma.hit _ jz
    have mem0 := List.mem_append.mp (pe.mem_iff.mp ((al.exacts _).mpr u))
    have rem := mem0.resolve_left (by
      intro k0;have := (h.labels _ k0).2;rw [mate_back] at this;exact off this)
    have cut := List.perm_cons_erase rem
    have := cut.length_eq
    rw [List.length_cons] at this
    have extra := anchors G P (s:=l.erase (mate z)) (fun _ e => sub _ (mem _ (List.mem_of_mem_erase e)))
    rw [show (D:Int)-b=(↑a-↑b)+(l.erase (mate z)).length by omega]
    apply (Receives.anchor (lay.both extra) (sub _ u) red).move
    apply List.perm_iff_count.mpr;intro w0
    have := List.perm_iff_count.mp pe w0
    have := List.perm_iff_count.mp cut w0
    simp only [List.count_append,List.count_cons] at *;omega
  obtain ⟨t0,j0,hu,e1,g1⟩ := lead.mark vv ma sub sep incl nd arm must
  obtain ⟨l0,p0,l1,src⟩ := hu.split al
  apply Receives.lower (e:=(D:Int)-b) (d:=((a:Int)-b)+l0.length) _ (by omega)
  apply ((g1.collect (anchors G P (fun _ e => sub _ (src _ e)))).receives hit).move
  apply List.perm_iff_count.mpr;intro w0
  have := List.perm_iff_count.mp p0 w0
  simp only [List.count_append] at *;omega

#print axioms Finish.Crew.marked
end WildCycles.Finish
