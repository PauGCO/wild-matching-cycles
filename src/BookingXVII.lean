import SettleXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

/-- The left attachment goes through a ring vertex. The opposite one
may use its matching edge directly. -/
structure Booking (G : Game n) (A V Q : Nat → Prop) (N D a b x y z : Nat)
    (o s : List Nat) : Prop where
  full : FullList A ([a,b]++s) D
  first : Q x
  last : Q y
  diff : x=y → N=1
  left : Tie G V x a [z]
  right : Tie G V y b o
  off : V (mate b) → mate b∈o

theorem Booking.details (bk : Booking G A V Q N D a b x y z o s) :
    A a ∧ A b ∧ (z::o).Nodup ∧ (∀v∈z::o,V v) ∧ (z::o).length≤2 ∧
    (∀v∈s,A v) ∧ FullList (fun v => v∈s) s s.length := by
  have neq : a≠b := by have := (List.nodup_append.mp bk.full.simple).1;simpa using this
  have aa := (bk.full.exacts a).mp (by simp)
  have ab := (bk.full.exacts b).mp (by simp)
  obtain ⟨_,l⟩ := bk.left.list
  obtain ⟨nd,r0⟩ := bk.right.list
  have hz := l z (by simp)
  refine ⟨aa,ab,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,fun _ e => (bk.full.exacts _).mp
    (List.mem_append.mpr (.inr e)),rfl,(List.nodup_append.mp bk.full.simple).2.1,fun _ => Iff.rfl⟩
  · intro h;exact neq (mate_inj (hz.2.symm.trans (r0 _ h).2))
  · intro v h;rcases List.mem_cons.mp h with rfl|e;exact hz.1;exact (r0 _ e).1
  have : o.length≤1 := by cases bk.right <;> simp
  simp;omega

theorem Prepared.book (f0 : Prepared G C A P V Q H p q k D N w M u)
    (win : Window n m k d D g w u) (small : N+u≤g) :
    ∃a b x y z o s,Booking G A V Q N D a b x y z o s ∧ (M=0 → o.length=1) ∧
      (0<M → o=[]) := by
  have f1 := f0.data
  have pm := f0.pairs
  have ng := f1.num
  have count : w+M+(2-M)≤D ∧ w+M+1≤D := by cases win;omega
  have pk : Picks (max 1 (2-M)) (fun v => H v ∧ A (mate v)) := by
    apply picks_mono (drop_set (p:=max 1 (2-M)) f1.common f1.loose (by omega)) (Nat.le_refl _)
    exact fun _ h => ⟨h.1,Classical.byContradiction (fun e => h.2 ⟨f1.sub _ h.1,e⟩)⟩
  have make : ∀x,Q x → ∀v,H v ∧ A (mate v) → Tie G V x (mate v) [v] := by
    intro x h v e
    simpa only [mate_back] using Tie.via (x:=x) (a:=mate v) (V:=V) (G:=G)
      (by rw [mate_back];exact f1.sub _ e.1) (by rw [mate_back];exact f1.red _ h _ e.1)
      (by rw [mate_back];exact (G.pair (f1.regions.bv _ (f1.sub _ e.1))
        (f1.regions.ba _ e.2) (has_mate v)).1)
  have both : ∀a b,A a → A b → a≠b → ∃s,FullList A ([a,b]++s) D := by
    intro a b ha hb ne
    obtain ⟨t,fl⟩ := takeFull f1.anchors.1 f1.anchors.2
    obtain ⟨s0,pe⟩ := removeSub (s:=t) (show [a,b].Nodup by simp [ne]) (by
      intro v h; apply (fl.exacts _).mpr
      simp at h;rcases h with rfl|rfl;exact ha;exact hb)
    exact ⟨s0,fl.change pe⟩
  by_cases zero : M=0
  · obtain ⟨v,z,hv,hz,ne⟩ := two_points pk (by omega)
    obtain ⟨x,hx⟩ := first_at f0.qc.1 ng
    obtain ⟨y,hy,diff⟩ := chooseLast f0.qc.1 hx ng
    obtain ⟨s0,fl⟩ := both _ _ hv.2 hz.2 (fun e => ne (mate_inj e))
    exact ⟨_,_,_,_,_,_,_,⟨fl,hx,hy,diff,make x hx v hv,make y hy z hz,by simp [mate_back]⟩,
      by simp,by omega⟩
  obtain ⟨b,hb⟩ := first_at f0.direct.1 (by omega)
  obtain ⟨y0,h0⟩ := f0.off _ hb.1 hb.2
  obtain ⟨x,hx,ne⟩ := chooseLast f0.qc.1 y0 ng
  obtain ⟨v,hv⟩ := first_at pk (by omega)
  obtain ⟨s0,fl⟩ := both _ _ hv.2 hb.1 (fun e => hb.2 (by rw [←e,mate_back];exact f1.sub _ hv.1))
  exact ⟨_,_,_,_,_,_,_,⟨fl,hx,y0,fun h => ne h.symm,make x hx v hv,.direct h0,
    fun h => False.elim (hb.2 h)⟩,by omega,by simp⟩

theorem Booking.ports (bk : Booking G A V Q N D a b x y z o s)
    (f0 : Scene G A P V Q H p q k D N w M) :
    let U := LeftV V (z::o)
    MatchTo G (Ports U s) (fun v => v∈s) ∧ Covered (w+M) (fun v => U v ∧ ¬Ports U s v) ∧
      ∀v,U v → ¬Ports U s v → ¬A (mate v) := by
  intro U
  have off : ∀v,U v → ¬Ports U s v → ¬A (mate v) := by
    intro v h fail av
    rcases List.mem_append.mp ((bk.full.exacts _).mpr av) with e|e
    · apply h.2
      simp at e
      rcases e with eq|eq
      · apply List.mem_cons.mpr;left;have := (bk.left.list.2 z (by simp)).2;rw [←eq,mate_back] at this;exact this.symm
      have r : mate b=v := by rw [←eq,mate_back]
      exact .tail _ (r ▸ bk.off (r.symm ▸ h.1))
    exact fail ⟨h,e⟩
  refine ⟨⟨fun v e => ⟨e.2,?_⟩⟩,restrict_cov f0.loose (fun _ z0 => ⟨z0.1.1,off _ z0.1 z0.2⟩),off⟩
  have ha := (bk.full.exacts _).mp (List.mem_append.mpr (.inr e.2))
  exact (G.pair (f0.regions.ba _ ha) (f0.regions.bv _ e.1.1) (has_mate _).symm).1

#print axioms Finish.Prepared.book
end WildCycles.Finish
