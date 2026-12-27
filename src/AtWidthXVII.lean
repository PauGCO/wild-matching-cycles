import SwingXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

/-- Case IV once w positions are occupied and the exceptional component
has two assignments. At most one position fails to work after allowing
an exceptional end to move. -/
theorem Booking.atWidth (bk : Booking G A V Q N D a b x y z o s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) l₂ t (w+M) B i c)
    (len : t.length+(z::o).length=w) : Has n (2*k+d) G.red := by
  let U := LeftV V (z::o)
  let J := Ports U s
  have f1 := f0.src.data
  have := f0.count
  have sz := st.size
  have paid := st.paid
  obtain ⟨_,_,nd,src,lim,am,sl⟩ := bk.details
  have incl : ∀u,J u → U u := fun _ h => h.1
  by_cases stop : Stopped G P U J l₂ t (w+M)
  case neg =>
    obtain ⟨v,B0,i0,c0,next,_,_⟩ := localMove stop
    exact bk.finalize f0.src f0.win f0.no f0.stock f0.all next
      (j:=r-1) (by rw [List.length_cons (a:=v)];omega) (.inl rfl)
  let S := (z::o)++t
  have sn : S.Nodup := List.nodup_append.mpr ⟨nd,(List.nodup_append.mp st.simple).1,
      by rintro x hx y hy rfl;exact (st.positions _ hy).2 hx⟩
  have sv : ∀v∈S,V v := fun _ e =>
    (List.mem_append.mp e).elim (src _) (fun h => (st.positions _ h).1)
  have ss : S.length=w := by unfold S;rw [List.length_append];omega
  have sub : ∀v,V v → v∉S → U v ∧ v∉t := fun _ e h =>
    ⟨⟨e,fun f => h (List.mem_append.mpr (.inl f))⟩,fun f => h (List.mem_append.mpr (.inr f))⟩
  have sep : Sep P U := fun _ h e => f1.regions.vx _ e.1 (.inr h)
  obtain ⟨ma,_,_⟩ := bk.ports f1
  have final : ∀Y : Nat → Prop,Enough G C U Y t →
      (∀h : List Nat,h.length+1=q.length → (∀v∈h,H v) →
       ∀v,U v → v∉t → Y v → Hit G P U J l₂ t B i v ∨
        Receives G A P ([a,b]++S++q++h++s++l₂) r v) → Has n (2*k+d) G.red := by
    intro Y en go
    refine f0.closeLast bk.full sn sv ss en sub ?_
    intro h lh wh
    obtain ⟨lay,recv⟩ := bk.frame f1 st lh wh
    refine ⟨⟨_,by omega,lay⟩,?_⟩
    intro v hv off e
    rcases go h lh wh v hv off e with hit|done
    · exact (recv _ (hit.receive st.crew ma st.simple sep incl sl)).lower (by omega)
    exact done
  rcases f0.obstruction st incl stop len (by simp) (by omega) with enough|⟨_,miss,tight⟩
  · exact final _ enough (fun _ _ _ _ _ _ e => .inl e)
  obtain ⟨Y,bound,use,work⟩ := bk.swing f0 st len miss tight
  by_cases go : ∃v,U v ∧ v∉t ∧ H v ∧ Y v
  · obtain ⟨v,hv,off,hh,e⟩ := go
    refine f0.closeMore bk.full
      (List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim hv.2 off,sn⟩)
      (by intro j h;rcases List.mem_cons.mp h with rfl|a0;exact hv.1;exact sv _ a0)
      (by rw [List.length_cons,ss]) ?_
    intro h lh wh
    apply ((work h lh wh v hh).2 e).move
    apply List.perm_iff_count.mpr;intro j;simp only [List.count_cons,List.count_append];omega
  have pool : Picks 2 (fun v => U v ∧ v∉t ∧ H v) := by
    apply picks_mono (drop_set (p:=2) f1.common (coverList S) (by omega)) (by omega)
    exact fun _ e => ⟨(sub _ (f1.sub _ e.1) e.2).1,(sub _ (f1.sub _ e.1) e.2).2,e.1⟩
  refine final (fun v => Y v ∨ H v) (.inl (reduceMiss bound pool
    (fun _ e off hv y0 => go ⟨_,e,off,hv,y0⟩))) ?_
  intro h lh wh v hv off e
  exact e.imp (use _ hv off) (fun hh => (work h lh wh v hh).1)

#print axioms Finish.Booking.atWidth
end WildCycles.Finish
