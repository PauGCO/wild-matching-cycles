import FixedXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

/-- Case III of the local extension, for all lengths in the window.
The argument gives the game cycle itself. -/
theorem Prepared.minimumPairs (f0 : Prepared G C A P V Q H p q k D N w M u)
    (win : Window n m k d D g w u) (no : ¬ Has n (m+1) G.blue) (width : 2≤w)
    (res : Stock G C P r l₁) (pe : p.Perm (l₁++l₂)) (eq : r+N+u=g)
    (none : ∀x∈l₂, mate x∉l₂)
    (rich : M=N+u → ∃y∈l₂,DegreeV G V y (w+1)) :
    Has n (2*k+d) G.red := by
  obtain ⟨iso,ex⟩ := f0.exhaust win res pe eq none
  obtain ⟨a,b,x,y,z,o,s,bk,_,_⟩ := f0.book win (by omega)
  obtain ⟨_,_,nd,src,lim,_,sl⟩ := bk.details
  have f1 := f0.data
  have inv := f1.ordinary.change pe
  have len := inv.length
  rw [List.length_append,res.len] at len
  have bal := balances win
  have np := f1.num
  have sm := f1.small
  have cap := win.room
  have mar := win.margin
  have pm := f0.pairs
  have short : 1≤(z::o).length := by simp
  let α := (z::o).length
  let U := LeftV V (z::o)
  let J := Ports U s
  let X := fun y => P y ∧ ¬DegreeV G V y (w+1) ∧ ¬P (mate y)
  let w0 := w-α
  have wa : w0+α=w := by unfold w0 α;omega
  have ha : 1≤α := short
  obtain ⟨ma,loose,off⟩ := bk.ports f1
  have act : ∀x∈l₂,P x := fun _ h => (inv.exacts _).mp (List.mem_append.mpr (.inr h))
  have low : ∀x∈l₂,DegreeV G V x w := fun _ h => f0.low _ (act _ h)
  have rg : ∀x∈l₂,¬X x → DegreeV G V x (w+1) := fun _ h e =>
    Classical.byContradiction (fun neg => e ⟨act _ h,neg,iso _ h⟩)
  have small : ∀x∈l₂,DegreeV G U x w0 := fun _ h => shrink (low _ h) _ (by unfold α at *;omega)
  have good : ∀x∈l₂,¬X x → DegreeV G U x (w0+1) := fun _ h e =>
    shrink (rg _ h e) _ (by unfold α at *;omega)
  have incl : ∀v,J v → U v := fun _ h => h.1
  have sep : Sep P U := fun _ h v0 => f1.regions.vx _ v0.1 (.inr h)
  have apart : Sep X U := fun _ h => sep _ h.1
  have mates : ∀v,U v → ¬J v → mate v∈l₂ ∧ G.red (mate v) v := by
    intro v hv nj
    have mem := ex _ hv.1 (off _ hv nj)
    exact ⟨mem,(G.pair (f0.out _ (act _ mem)).1 (f1.regions.bv _ hv.1) (has_mate _).symm).1⟩
  have start : Attain G P U J l₂ (w+M) w0 := by
    rw [show w+M=w0+(M+α) by omega]
    refine growFull (w:=w0) (N:=N+α) (u:=u) (List.nodup_append.mp inv.simple).2.1 act sep incl
      (by rw [show w0+(M+α)=w+M by omega];exact loose) small (by omega)
      (by omega) (by omega) ?_ (by omega)
    intro e
    obtain ⟨v,hv,hit⟩ := rich (by omega)
    exact ⟨v,hv,shrink hit _ (by unfold α at *;omega)⟩
  have cover : ∀{t B i c},Stage G P U J l₂ t (w+M) B i c →
      Covered B (fun v => Plain U J t v ∨ X v) := by
    intro t B i c st
    have := st.size
    have := st.slack
    have h : B=w+M+i-t.length+(N-M+u) := by omega
    rw [h];exact st.left.add f0.few
  by_cases next : Attain G P U J l₂ (w+M) (w0+1)
  · by_cases zero : r=0
    · obtain ⟨_,_,_,_,sz,st⟩ := next
      exact bk.finalize f0 win no res pe st (j:=0) (by unfold α at *;omega) (.inl (by omega))
    by_cases two : Attain G P U J l₂ (w+M) (w0+2)
    · obtain ⟨_,_,_,_,sz,st⟩ := two
      exact bk.finalize f0 win no res pe st (j:=r-1) (by unfold α at *;omega) (.inl rfl)
    obtain ⟨t,B,i,c,sz,st⟩ := next
    obtain ⟨_,cr,mn⟩ := st.crew.minimum
    have f2 := st.alt cr
    have stop : ¬Attain G P U J l₂ (w+M) (t.length+1) := by rw [sz];exact two
    refine bk.finalize f0 win no res pe f2 (j:=r) (by unfold α at *;omega) (.inr ⟨rfl,?_⟩)
    intro _
    refine .inl ⟨id,?_⟩
    rintro j0 ⟨⟨_,hv,neg⟩,fail⟩
    apply False.elim
    have := f2.size
    exact fail (f2.late sep incl mn stop small good sz apart (cover f2) (by omega)
      mates sl ma ⟨hv,fun e => neg (List.mem_append.mpr (.inl e))⟩
      (fun e => neg (List.mem_append.mpr (.inr e))))
  obtain ⟨t,B,i,c,sz,st⟩ := start
  obtain ⟨c0,cr,mn⟩ := st.crew.minimum
  have f2 := st.alt cr
  have stop : ¬Attain G P U J l₂ (w+M) (t.length+1) := by rw [sz];exact next
  have := f2.size
  have := f2.paid
  have cov := cover f2
  have led := f2.rigid sep incl mn stop small good (by omega)
    (fun {_ _} l0 e => (good _ (f2.ord sep l0) e).left (by omega)) apart cov (by omega)
  have st0 := f2.alt led.crew
  obtain ⟨v,_,hv,fresh,plan⟩ := bk.slide (C:=C) (r:=r) f1 st0 led cov
    (fun {_} l0 => st0.seeCap sep stop low rg (by unfold α at *;omega) led cov l0 (by simp))
    (by omega) (by unfold α at *;omega) (by omega)
  have simp0 : ((z::o)++t).Nodup := List.nodup_append.mpr ⟨nd,(List.nodup_append.mp st.simple).1,
    by rintro x hx y hy rfl;exact (st.positions _ hy).2 hx⟩
  refine f1.settle win no f0.ring f0.vc.1 bk.full res pe
    (List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim hv.2 fresh,simp0⟩) ?_
    (i:=r) (by rw [List.length_cons,List.length_append];unfold α at *;omega) (.inr ⟨rfl,plan⟩)
  intro j0 h
  rcases List.mem_cons.mp h with rfl|e
  · exact hv.1
  exact (List.mem_append.mp e).elim (src _) (fun h => (st.positions _ h).1)

#print axioms Finish.Prepared.minimumPairs
end WildCycles.Finish
