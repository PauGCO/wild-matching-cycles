import SlideXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

theorem Booking.frame (bk : Booking G A V Q N D a b x y z o s)
    (f0 : Scene G A P V Q H p q k D N w M)
    (st : Stage G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) l₁ t (w+M) B i c)
    (lh : h.length+1=q.length) (wh : ∀u∈h,H u) :
    let L0 := [a,b]++((z::o)++t)++q++h++s++l₁
    Lay G A P L0 ((D:Int)-B-1) ∧
    ∀v,Receives G (fun u => u∈s) P (s++(t++l₁)) ((s.length:Int)-B-1) v →
      Receives G A P L0 ((D:Int)-B-2) v := by
  intro L0
  let U := LeftV V (z::o)
  obtain ⟨aa,ab,_,_,_,am,sl⟩ := bk.details
  obtain ⟨ma,_,_⟩ := bk.ports f0
  have sep : Sep P U := fun _ h e => f0.regions.vx _ e.1 (.inr h)
  have lay := (st.crew.realize ma st.simple sep (fun _ e => e.1) sl).wider am
  have rail := railQ f0.red f0.others bk.first bk.last bk.diff
  have piece := rail.stay aa ab P bk.left bk.right lh wh
  have slen := bk.full.length
  simp at slen
  have pe : (([a,b]++([z]++o)++q++h)++(s++(t++l₁))).Perm L0 := by
    unfold L0;apply List.perm_iff_count.mpr
    intro w0;simp only [List.count_cons,List.count_nil,List.count_append];omega
  constructor
  · rw [show (D:Int)-B-1=1+((s.length:Int)-B) by omega]
    exact (lay.add piece).move pe
  exact fun _ e => (((e.wider am).keep (Lay.single piece)).move pe).lower (by omega)

theorem Booking.finalize (bk : Booking G A V Q N D a b x y z o s)
    (f0 : Prepared G C A P V Q H p q k D N w M u)
    (win : Window n m k d D g w u) (no : ¬ Has n (m+1) G.blue)
    (res : Stock G C P r l₁) (pe : p.Perm (l₁++l₂))
    (st : Stage G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) l₂ t (w+M) B i c)
    (budget : (z::o).length+t.length+j+(N-1)=k-g)
    (plan : j=r-1 ∨ (j=r ∧ (0<r →
      Adequate G C (FreshIndex C V ((z::o)++t))
        (fun v => Receives G (fun u => u∈s) P (s++(t++l₂)) ((s.length:Int)-B-1) (C.v v))))) :
    Has n (2*k+d) G.red := by
  obtain ⟨_,_,nd,src,_,_,_⟩ := bk.details
  have f1 := f0.data
  have sz := f1.ordinary.length
  have np := f1.num
  have lt := f1.small
  have sk := win.room
  have lim := pe.length_eq
  rw [List.length_append,res.len] at lim
  have := st.size
  have := st.paid
  refine f1.settle win no f0.ring f0.vc.1 bk.full res pe
    (List.nodup_append.mpr ⟨nd,(List.nodup_append.mp st.simple).1,
      by rintro x hx y hy rfl;exact (st.positions _ hy).2 hx⟩)
    (fun _ e => (List.mem_append.mp e).elim (src _) (fun h => (st.positions _ h).1))
    (i:=j) (by rw [List.length_append];omega) ?_
  rcases plan with eq|⟨eq,ok⟩
  · exact .inl ⟨eq,fun _ lh wh => ⟨_,by omega,(bk.frame f1 st lh wh).1⟩⟩
  have room : ∀h : List Nat,h.length+1=q.length → (∀v∈h,H v) →
      Room G A P ([a,b]++((z::o)++t)++q++h++s++l₂) r :=
    fun _ e g0 => ⟨_,by omega,(bk.frame f1 st e g0).1⟩
  right;refine ⟨eq,?_⟩
  by_cases zero : r=0
  · subst zero;exact .inl ⟨rfl,room⟩
  refine .inr ⟨fun v => Receives G (fun u => u∈s) P (s++(t++l₂)) ((s.length:Int)-B-1) v,
    ok (by omega),fun h lh wh => ⟨room _ lh wh,fun v e => ?_⟩⟩
  exact ((bk.frame f1 st lh wh).2 _ e).lower (by omega)

/-- On a blind rich end, exactness exposes every ordinary vertex.
Otherwise the ledger covers every loose position. -/
theorem Stage.late (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (rich : ∀x∈p,¬X x → DegreeV G V x (w+1))
    (late : t.length=w+1)
    (apart : Sep X V) (cov : Covered b (fun z => Plain V J t z ∨ X z))
    (space : a<b)
    (mates : ∀z,V z → ¬J z → mate z∈p ∧ G.red (mate z) z)
    (al : FullList A s D) (ma : MatchTo G J A)
    (vz : V z) (off : z∉t) :
    Receives G A P (s++(t++p)) ((D:Int)-b-1) z := by
  by_cases jz : J z
  · exact st.receive sep incl al ma vz off (.inl jz)
  by_cases seen : ∀{x j},Lead G P V J (t++p) b a c x j → ¬X x → Picks 1 (FreeR G V t x)
  · have led := st.rigid sep incl mn stop low rich (by omega) seen apart cov space
    have bill := exhaustPick led.total cov (fun _ e => billIn e) (by omega) (.inl ⟨vz,off,jz⟩)
    obtain ⟨_,_,l,h⟩ := billOut apart bill vz
    exact ((l.realize ma st.simple sep incl al).receives h.2).lower (by omega)
  obtain ⟨x,neg⟩ := Classical.not_forall.mp seen
  obtain ⟨j,neg⟩ := Classical.not_forall.mp neg
  obtain ⟨l,neg⟩ := Classical.not_imp.mp neg
  obtain ⟨hx,neg⟩ := Classical.not_imp.mp neg
  have full := allSpent (v:=0) (rich _ (st.ord sep l) hx) (by omega) neg
  obtain ⟨mem,hit⟩ := mates z vz jz
  obtain ⟨_,_,lead,_⟩ := l.expose st.simple sep incl (fun _ e h => full _ (st.spent sep e h))
    (List.mem_append.mpr (.inr mem)) (st.ordinary _ mem)
  exact ((lead.realize ma st.simple sep incl al).receives hit).lower (by omega)

#print axioms Finish.Booking.finalize
#print axioms Finish.Stage.late
end WildCycles.Finish
