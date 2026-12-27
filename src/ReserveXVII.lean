import ShortfallXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

structure Reserve (G : Game n) (C : Tour n m G.blue) (A P V Q H : Nat → Prop)
    (p q l₁ l₂ : List Nat) (k D N w M u d g r : Nat) : Prop where
  src : Prepared G C A P V Q H p q k D N w M u
  win : Window n m k d D g w u
  no : ¬ Has n (m+1) G.blue
  stock : Stock G C P r l₁
  all : p.Perm (l₁++l₂)
  eq : r+N+u=g+1
  pos : 1≤r
  width : 2≤w

theorem Reserve.count (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r) :
    l₂.length+2=w+N+u ∧ l₂.length+2*r+1≤D ∧ w+r+N-1=k-g ∧ M≤N ∧ 1≤N ∧
    1≤r ∧ w+2≤D ∧ 2≤w ∧ M≤D := by
  have bal := balances f0.win
  have len := f0.all.length_eq
  rw [List.length_append,f0.stock.len,f0.src.data.ordinary.length] at len
  have := f0.src.data.num
  have := f0.src.data.small
  have := f0.src.pairs
  have := f0.win.margin
  have := f0.win.room
  have := f0.eq
  have := f0.pos
  have := f0.width
  omega

theorem Reserve.active (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r) :
    l₂.Nodup ∧ (∀x∈l₂,P x) ∧ (∀x∈l₂,C.Out x) ∧ (∀x∈l₂,DegreeV G V x w) ∧
      (∀x∈l₂,mate x∉l₂ → ¬P (mate x)) ∧ (M=N+u → ∃x∈l₂,DegreeV G V x (w+1)) := by
  have all := f0.src.data.ordinary.change f0.all
  have act : ∀x∈l₂,P x := fun _ h => (all.exacts _).mp (List.mem_append.mpr (.inr h))
  have iso : ∀x∈l₂,mate x∉l₂ → ¬P (mate x) := by
    intro x h bad pm
    have e := (List.mem_append.mp ((all.exacts _).mpr pm)).resolve_right bad
    have := f0.stock.stable _ e
    rw [mate_back] at this
    exact (List.nodup_append.mp all.simple).2.2 _ this _ h rfl
  refine ⟨(List.nodup_append.mp all.simple).2.1,act,fun _ h => f0.src.out _ (act _ h),
    fun _ h => f0.src.low _ (act _ h),iso,?_⟩
  intro eq
  have := f0.count
  obtain ⟨x,hx⟩ := first_at (pickedList (List.nodup_append.mp all.simple).2.1) (by omega)
  by_cases hit : DegreeV G V x (w+1)
  · exact ⟨x,hx,hit⟩
  by_cases pm : mate x∈l₂
  · exact ⟨_,pm,f0.src.two _ (act _ hx) (act _ pm) hit⟩
  obtain ⟨_,cover⟩ := f0.src.few
  obtain ⟨_,le,_⟩ := cover _ ⟨act _ hx,hit,iso _ hx pm⟩
  omega

theorem Reserve.obstruction (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (st : Stage G P (LeftV V o) J l₂ t B b a c)
    (incl : ∀u,J u → LeftV V o u) (stop : Stopped G P (LeftV V o) J l₂ t B)
    (len : t.length+o.length=w) (pos : 1≤o.length) (bound : B+a-t.length+(N-M+u)≤b+2) :
    let U := LeftV V o
    Enough G C U (Hit G P U J l₂ t b a) t ∨
    (B+a-t.length+(N-M+u)=b+2 ∧ Covered 2 (Miss G P U J l₂ t b a) ∧
      (a<b → ∃X, Ledger G P U J X t (t++l₂) b a ∧
        Covered (b+2) (fun z => Plain U J t z ∨ X z) ∧
        ∀{x j},Lead G P U J (t++l₂) b a 0 x j → ¬Picks 2 (FreeR G U t x))) := by
  intro U
  have := f0.count
  have := st.size
  obtain ⟨_,act,out,low,iso,_⟩ := f0.active
  have sep : Sep P U := fun _ h e => f0.src.data.regions.vx _ e.1 (.inr h)
  obtain ⟨_,cr,mn⟩ := st.crew.minimum
  refine (st.alt cr).shortfall sep incl mn stop (fun _ h => shrink (low _ h) _ (by omega)) out
    (restrict_cov f0.src.few ?_) (by omega) bound
  rintro x ⟨hx,neg,pm⟩
  exact ⟨act _ hx,fun e => neg (shrink e _ (by omega)),iso _ hx pm⟩

theorem Reserve.closeMore (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (full : FullList A ([a,b]++s) D)
    (tn : t.Nodup) (tv : ∀z∈t,V z) (len : t.length=w+1)
    (make : ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
        Room G A P ([a,b]++t++q++h++s++l₂) (r+1)) : Has n (2*k+d) G.red := by
  have := f0.count
  refine f0.src.data.settle f0.win f0.no f0.src.ring f0.src.vc.1 full f0.stock f0.all tn tv
    (i:=r-1) (by omega) (.inl ⟨rfl,?_⟩)
  rw [show (2*(r:Int)-↑(r-1))=↑r+1 by omega]
  exact make

theorem Reserve.closeLast (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (full : FullList A ([a,b]++s) D)
    (tn : t.Nodup) (tv : ∀z∈t,V z) (len : t.length=w)
    (en : Enough G C U Y o)
    (sub : ∀z,V z → z∉t → U z ∧ z∉o)
    (make : ∀h : List Nat,h.length+1=q.length → (∀z∈h,H z) →
        Room G A P ([a,b]++t++q++h++s++l₂) r ∧
        ∀v,U v → v∉o → Y v → Receives G A P ([a,b]++t++q++h++s++l₂) r v) :
    Has n (2*k+d) G.red := by
  have := f0.count
  refine f0.src.data.settle f0.win f0.no f0.src.ring f0.src.vc.1 full f0.stock f0.all tn tv
    (i:=r) (by omega) (.inr ⟨rfl,.inr ⟨fun z => U z ∧ z∉o ∧ Y z,
      en.ring (F0:=fun v => U v ∧ v∉o ∧ Y v) sub (fun _ a0 b0 c0 => ⟨a0,b0,c0⟩),?_⟩⟩)
  exact fun _ e g0 => ⟨(make _ e g0).1,fun _ h => (make _ e g0).2 _ h.1 h.2.1 h.2.2⟩

#print axioms Finish.Reserve.obstruction
end WildCycles.Finish
