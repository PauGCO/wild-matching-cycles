import FourXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

theorem fiveBlue (sub : ∀v,V v → InTour C v) (vc : Picks 9 V)
    (hx : C.Out x) (h : ¬DegreeV G V x 5) : Picks 5 (Mask G C x) := by
  have cap := (pick_or_cover 4 (fun v => V v ∧ G.red x v)).resolve_left h
  have av : Picks 5 (Avoid G V x) :=
    picks_mono (drop_set (p:=5) vc cap (by omega)) (Nat.le_refl _)
      (fun _ e => ⟨e.1,fun r => e.2 ⟨e.1,r⟩⟩)
  have pts := on_positions (c:=C) (P:=Avoid G V x) (fun _ t => sub _ t.1) av
  exact picks_mono pts (Nat.le_refl _) (fun _ e =>
    ⟨e.1,(G.cover _ _ hx.1 (C.bound _ e.1) (hx.2 _ e.1)).resolve_left e.2.2⟩)

theorem bigPair (o : Prepared G C A P V (ExceptionalBase G C x) H p q 5 6 1 3 M 0)
    (hx : C.Out x) (peak : Picks 6 (Mask G C x)) (no : ¬Has n (m+1) G.blue) (len : m=15)
    (py : P y) (pm : P (mate y)) : DegreeV G V y 5 ∨ DegreeV G V (mate y) 5 := by
  have cl : ∀z,P z → Sep (Mask G C z) (Shifted m (Mask G C x)) := by
    rintro z h _ blue ⟨i,hi,rfl⟩
    exact o.data.sep _ ⟨o.out _ h,i,hi,blue.2⟩ h
  apply Classical.or_iff_not_imp_left.mpr
  intro small
  apply Classical.byContradiction
  intro other
  have := pair_capacity no (o.out _ py) (o.out _ pm) hx (has_mate _) (cl _ py) (cl _ pm)
    (fiveBlue o.ring o.vc.1 (o.out _ py) small) (fiveBlue o.ring o.vc.1 (o.out _ pm) other) peak
  omega

theorem directLast (o : Prepared G C A P V Q H p q 5 6 1 3 1 0)
    (strong : ∀y,P y → P (mate y) → DegreeV G V y 5 ∨ DegreeV G V (mate y) 5)
    (len : h.length=1) (J : Nat → Prop)
    (inc : ∀z,J z → LeftV V h z)
    (st : Stage G P (LeftV V h) J p t 4 b a c) (sz : t.length=2)
    (stop : ¬Attain G P (LeftV V h) J p 4 (t.length+1))
    (sup : Picks 5 (fun v => LeftV V h v ∧ H v)) :
    Helps G P (LeftV V h) J H p t b a := by
  let U := LeftV V h
  have ord := o.data.ordinary
  have sep : Sep P U := fun _ h e => o.data.regions.vx _ e.1 (.inr h)
  have low : ∀y∈p,DegreeV G U y 2 :=
    fun _ e => shrink (o.low _ ((ord.exacts _).mp e)) h (by omega)
  apply Classical.byContradiction
  intro neg
  obtain ⟨x,j,d,hx,l,f⟩ := st.hot sep inc stop low sz ord.length sup neg
  have px := (ord.exacts _).mp hx
  have weak : ¬DegreeV G V x 4 := fun g => f ((shrink (w':=3) g h (by omega)).left (by omega))
  have pm : P (mate x) := by
    apply Classical.byContradiction
    intro off
    obtain ⟨_,cov⟩ := o.few
    obtain ⟨_,small,_⟩ := cov _ ⟨px,weak,off⟩
    omega
  have bd := st.paid
  have cover := st.uncovered sup neg sz (by omega)
  have cost := (coverList h).add ((coverList t).add cover)
  have bad : ∀y,P y → ¬DegreeV G V y 5 := by
    intro y py high
    obtain ⟨d,i,f',ab⟩ := (st.alt l.info.1).allOpen sep inc neg l
      (by rw [sz];exact low _ hx) f y ((ord.exacts _).mpr py)
    obtain ⟨z,⟨vz,red⟩,off⟩ := has_extra high cost (by omega)
    have uv : U z := ⟨vz,fun e => off (.inl e)⟩
    have ft : z∉t := fun e => off (.inr (.inl e))
    exact off (.inr (.inr ⟨(st.alt f'.info.1).unmatched sep stop f' ⟨uv,ft,red⟩,
      fun hz => ab z uv hz ft red⟩))
  exact (strong _ px pm).elim (bad _ px) (bad _ pm)

theorem Prepared.direct15 (o : Prepared G C A P V Q H p q 5 6 1 3 1 0)
    (strong : ∀y,P y → P (mate y) → DegreeV G V y 5 ∨ DegreeV G V (mate y) 5) :
    Has n 15 G.red := by
  have f := o.data
  obtain ⟨a,b,x,y,l₁,l₂,ch⟩ := selectQ f.regions.ba f.regions.bv o.qc.1 f.num o.direct.1
    o.off f.common f.sub f.red f.loose (by decide)
  have le : (l₁++l₂).length<2 := by have := ch.two;omega
  have al0 := ch.firstDirect le
  subst l₁
  have len : ([]++l₂).length=1 := by
    cases right : l₂ with
    | nil =>
      have vx : ¬V (mate a) := fun h => by have := ch.backL h;simp at this
      have vy : ¬V (mate b) := fun h => by have := ch.backR h;simp [right] at this
      obtain ⟨F,u⟩ := o.direct.2
      obtain ⟨i,hi,e⟩ := u a ⟨ch.left,vx⟩
      obtain ⟨j,hj,t⟩ := u b ⟨ch.right,vy⟩
      exact False.elim (ch.ne (e.symm.trans ((congrArg F (show i=j by omega)).trans t)))
    | cons h t => simp [right] at le; simp;exact List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨s,al⟩ := ch.leftovers f.anchors
  obtain ⟨ma,cap⟩ := f.ports ch al
  let U := LeftV V ([]++l₂)
  let J := Ports U s
  have sep : Sep P U := fun _ z h => f.regions.vx _ h.1 (.inr z)
  have incl : ∀z,J z → U z := fun _ z => z.1
  have ord : ∀z∈p,P z := fun _ e => (f.ordinary.exacts _).mp e
  have am : ∀z∈s,A z := fun _ e => (al.exacts _).mp (List.mem_append.mpr (.inr e))
  have sl : FullList (fun z => z∈s) s s.length :=
    ⟨rfl,(List.nodup_append.mp al.simple).2.1,fun _ => Iff.rfl⟩
  have sc := al.length
  simp at sc
  have low : ∀y∈p,DegreeV G U y 2 := fun _ e => shrink (o.low _ (ord _ e)) _ (by omega)
  obtain ⟨r,hr,dg⟩ := richOrdinary o.pc o.few o.two f.ordinary (by decide) (by decide) (.inl (by decide))
  have rich : ∃y∈p,DegreeV G U y 3 := ⟨_,hr,shrink dg _ (by omega)⟩
  have sup : Picks 5 (fun z => U z ∧ H z) :=
    picks_mono (drop_set (p:=5) f.common (coverList ([]++l₂)) (by omega))
      (Nat.le_refl _) (fun _ e => ⟨⟨f.sub _ e.1,e.2⟩,e.1⟩)
  have n4 : p.length=4 := f.ordinary.length
  by_cases success : Attain G P U J p 4 3
  · obtain ⟨t,B,i,c,sz,st⟩ := success
    have := st.size
    have := st.paid
    have lay := (st.crew.realize ma st.simple sep incl sl).wider am
    exact f.fixed ch al.simple am (List.nodup_append.mp st.simple).1 st.positions (by omega)
      lay (by omega) (by omega) (by decide)
  obtain ⟨t,B,i,c,sz,st⟩ := growFour (i:=2) (M:=1) f.ordinary.simple ord sep incl cap low n4
    (by decide) (fun _ => rich) (by decide)
  obtain ⟨z,vz,hz,off,c',h,good⟩ := directLast o strong len J incl st sz (by rwa [sz]) sup
  have := st.size
  have := st.paid
  have recv := ((st.alt h).receive sep incl sl ma vz off good).wider am
  exact f.change ch al.simple am (List.nodup_append.mp st.simple).1 st.positions (by omega) le
    hz vz off recv (by omega) (by omega) (by decide)

#print axioms Finish.bigPair
#print axioms Finish.directLast
#print axioms Finish.Prepared.direct15
end WildCycles.Finish
