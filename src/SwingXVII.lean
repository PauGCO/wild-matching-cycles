import ExtendXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

def Swing (G : Game n) (A P V H J : Nat → Prop) (t s q o p : List Nat)
    (a b r B i : Nat) :=
   ∃Y : Nat → Prop, Covered 3 (fun z => V z ∧ z∉t ∧ ¬Y z) ∧
     (∀z,V z → z∉t → Y z → Hit G P V J p t B i z) ∧
     ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
      ∀v,H v →
       let body := [a,b]++(o++t)++q++h++s++p
       Receives G A P body r v ∧ (Y v → Room G A P (v::body) (r+1))

theorem Booking.swing (bk : Booking G A V Q N D a b x y z o s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) l₂ t (w+M) B i c)
    (len : t.length+(z::o).length=w)
    (miss : Covered 2 (Miss G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) l₂ t B i))
    (tight : i<B → ∃X,
      Ledger G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) X t (t++l₂) B i ∧
      Covered (B+2) (fun v => Plain (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) t v ∨ X v) ∧
      ∀{u j},Lead G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) (t++l₂) B i 0 u j →
        ¬Picks 2 (FreeR G (LeftV V (z::o)) t u)) :
    Swing G A P (LeftV V (z::o)) H (Ports (LeftV V (z::o)) s) t s q (z::o) l₂ a b r B i := by
  let U := LeftV V (z::o)
  let J := Ports U s
  have f1 := f0.src.data
  have := f0.count
  have sz := st.size
  have paid := st.paid
  obtain ⟨aa,ab,_,_,lim,am,sl⟩ := bk.details
  have slen := bk.full.length
  simp at slen
  obtain ⟨ma,_,_⟩ := bk.ports f1
  have sep : Sep P U := fun _ h e => f1.regions.vx _ e.1 (.inr h)
  have incl : ∀u,J u → U u := fun _ h => h.1
  by_cases zero : o=[]
  · subst o
    refine ⟨Hit G P U J l₂ t B i,miss.weaken (by decide : 2≤3),fun _ _ _ e => e,?_⟩
    intro h lh wh v hv body
    obtain ⟨l,mv,arm⟩ := bk.half.arm f1 hv lh wh
    have pe : (l++([b]++(s++(t++l₂)))).Perm body := by
      unfold body;apply List.perm_iff_count.mpr;intro j
      have := List.perm_iff_count.mp mv j
      simp only [List.count_append,List.count_cons,List.count_nil] at *;omega
    have end0 := outlet (r:=r) arm (Lay.single (Piece.anchor G P ab)) pe
      ((st.crew.realize ma st.simple sep incl sl).wider am) (by omega) (by omega)
    refine ⟨end0.1,fun e => ?_⟩
    obtain ⟨_,sc,done⟩ := arm.merge (Lay.single (Piece.anchor G P ab)) pe
      ((Hit.receive e st.crew ma st.simple sep incl sl).wider am)
    exact ⟨_,by omega,done⟩
  have pos : 2≤(z::o).length := by
    have h : o.length≠0 := fun h => zero (List.eq_nil_of_length_eq_zero h)
    rw [List.length_cons];omega
  obtain ⟨X,led,cov,one⟩ := tight (by omega)
  obtain ⟨u,l0⟩ := led.crew.bare (by omega)
  obtain ⟨_,_,_,lo,_⟩ := f0.active
  have red := (lo _ (st.ord sep l0))
  have small := one l0
  obtain ⟨f2,g2,u0,B0,i0,mv,rod,cr,rfl,rfl⟩ := l0
  have tail := led.rest mv rod cr
  have clean : ∀j,U j → j∈g2 → j∈t := fun _ v0 e => st.spent sep
    (mv.mem_iff.mpr (List.mem_append.mpr (.inr e))) v0
  refine ⟨ContactAt G P U J g2 B0 i,tail.miss3 clean
    (by rw [show B0+3=B0+1+2 by omega];exact cov),?_,?_⟩
  · intro j e off hit
    rcases hit with ⟨jv,_⟩|⟨x0,j0,c0,l,hz⟩
    · exact .inl ⟨jv,fun h => off (st.spent sep h e)⟩
    exact .inr ⟨x0,j0,_,(l.more rod).move mv.symm,hz⟩
  intro h lh wh v hv body
  have other : ∃l t1,(l++(t1++(s++g2))).Perm body ∧ Arm G A P v l 1 ∧ Piece G A P t1 0 := by
    obtain ⟨w0,rfl⟩ : ∃w0,o=[w0] := by
      cases o with
      | nil => contradiction
      | cons w0 rest =>
        have e := List.eq_nil_of_length_eq_zero (l:=rest) (by simp only [List.length_cons] at lim;omega)
        subst rest;exact ⟨_,rfl⟩
    have hit : G.red u w0 ∨ G.red u z := by
      apply Classical.byContradiction
      intro neg
      apply small
      have pk := red.left (t:=t) (k:=2) (by simp at len;omega)
      apply picks_mono pk (by omega)
      intro j e
      refine ⟨⟨e.1,?_⟩,e.2⟩
      intro mem
      simp at mem;rcases mem with rfl|rfl
      · exact neg (.inr e.2.2)
      exact neg (.inl e.2.2)
    rcases hit with hit|hit
    · obtain ⟨l,pl,arm⟩ := bk.half.arm f1 hv lh wh
      refine ⟨l,_,?_,arm,rod.capPiece ab bk.right hit⟩
      unfold body;apply List.perm_iff_count.mpr;intro j
      have := List.perm_iff_count.mp mv j
      have := List.perm_iff_count.mp pl j
      simp only [List.count_cons,List.count_append,List.count_nil] at *;omega
    obtain ⟨l,pl,arm⟩ := bk.reverse.half.arm f1 hv lh wh
    refine ⟨l,_,?_,arm,rod.capPiece aa bk.left hit⟩
    unfold body;apply List.perm_iff_count.mpr;intro j
    have := List.perm_iff_count.mp mv j
    have := List.perm_iff_count.mp pl j
    simp only [List.count_cons,List.count_append,List.count_nil] at *;omega
  obtain ⟨l,t1,pe,arm,piece⟩ := other
  have end0 := outlet (r:=r) arm (Lay.single piece) pe
    ((cr.realize ma tail.simple sep incl sl).wider am) (by omega) (by omega)
  exact ⟨end0.1,fun e => end0.2 (receiveAt cr ma sl tail.simple sep incl am (by omega) e)⟩

#print axioms Finish.Booking.swing
end WildCycles.Finish
