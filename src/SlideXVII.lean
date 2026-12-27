import PluckXVII
import BookingXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

theorem Arm.wrap {l : List Nat} (arm : Arm G Y P v l d₀) (sub : ∀u,Y u → A u)
    (rail : Rail G H q x y) (ab : A b) (tie : Tie G V y b o)
    (len : h.length+1=q.length) (ok : ∀u∈h,H u) (hit : G.red x v) :
    Piece G A P (l++(v::(b::o))++q++h) d₀ := by
  obtain ⟨u,t0,red,sy,run⟩ := arm
  obtain ⟨r0,rn,pe⟩ := rail h len ok
  refine ⟨t0,b,d₀,1,_,sy.wider sub,.inl ⟨ab,rfl⟩,(run.turn (flipLink G)).concat
    (x:=v) (fun _ => red) (.push (fun _ => G.rsymm _ _ hit) (tie.append rn)),?_,by omega⟩
  apply List.perm_iff_count.mpr
  intro i
  have := List.perm_iff_count.mp pe i
  simp only [List.count_cons,List.count_append,List.count_reverse,List.count_nil] at *
  omega

theorem Rod.capPiece (rod : Rod G P U J p x y 0 0)
    (aa : A a) (tie : Tie G V u a [z]) (hit : G.red x z) :
    Piece G A P (a::z::p) 0 := by
  have link : Run (Link G) x p y := by
    have r0 := rod.walk
    clear rod hit
    induction r0 with
    | one => exact .one _
    | push e _ ih => exact .push (fun _ => e.1) ih
  cases tie with
  | via _ _ edge =>
    exact ⟨_,_,1,0,_,.inl ⟨aa,rfl⟩,.inr ⟨rod.right.base,rfl⟩,
      .push (fun _ => G.rsymm _ _ edge) (.push (fun _ => G.rsymm _ _ hit) link),.refl _,by decide⟩

theorem Booking.slide (bk : Booking G A V Q N D a b x y z o s)
    (f0 : Scene G A P V Q H p q k D N w M)
    (st : Stage G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) l₁ t (w+M) B i 0)
    (led : Ledger G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) X t (t++l₁) B i)
    (cov : Covered B (fun v => Plain (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) t v ∨ X v))
    (seen : ∀{u}, Lead G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) (t++l₁) B i 0 u 0 →
      G.red u z) (free : i<B) (gap : t.length+(z::o).length+2≤D)
    (cap : B+1+2*r≤D) :
    ∃v,H v ∧ LeftV V (z::o) v ∧ v∉t ∧
      Endgame G C A P V H a b r s (v::((z::o)++t)) q l₁ := by
  let U := LeftV V (z::o)
  let J := Ports U s
  have incl : ∀v,J v → U v := fun _ h => h.1
  have sep : Sep P U := fun _ e g0 => f0.regions.vx _ g0.1 (.inr e)
  obtain ⟨aa,ab,_,_,_,am,sl⟩ := bk.details
  obtain ⟨ma,_,_⟩ := bk.ports f0
  obtain ⟨u,lead⟩ := led.crew.bare (by omega)
  have pin := seen lead
  obtain ⟨l,w0,u0,B0,i0,pe,rod,rem,rfl,rfl⟩ := lead
  have rest := led.rest pe rod rem
  have pool : Picks 2 (fun v => U v ∧ v∉t ∧ H v) := by
    apply picks_mono (drop_set (p:=2) f0.common ((coverList t).add (coverList (z::o))) (by omega))
      (Nat.le_refl _)
    exact fun _ e => ⟨⟨f0.sub _ e.1,fun v => e.2 (.inr v)⟩,fun v => e.2 (.inl v),e.1⟩
  obtain ⟨v,hv,off,hh,l₃,l₄,d₂,d₃,pr,arm,intake,score⟩ :=
    rest.pluck sep incl ma sl (fun _ h e => st.spent sep
      (pe.mem_iff.mpr (List.mem_append.mpr (.inr e))) h) cov pool
  refine ⟨v,hh,hv,off,?_⟩
  have tip := rod.capPiece aa bk.left pin
  have rail := railQ f0.red f0.others bk.first bk.last bk.diff
  let Y := fun v => Receives G (fun u => u∈s) P l₄ (d₃-1) v
  have len := bk.full.length
  simp at len
  have sub : ∀u,V u → u∉v::((z::o)++t) → U u ∧ u∉v::t := by
    intro u hu e
    simp only [List.mem_cons,List.mem_append,not_or] at e
    exact ⟨⟨hu,by simp [e]⟩,by simp [e]⟩
  have work : ∀h : List Nat,h.length+1=q.length → (∀u∈h,H u) →
      let body := [a,b]++(v::((z::o)++t))++q++h++s++l₁
      Room G A P body r ∧ (0<r → Supply G A P Y body r) := by
    intro h lh wh body
    have piece := arm.wrap am rail ab bk.right lh wh (f0.red _ bk.first _ hh)
    have both := (Lay.single piece).add tip
    have move : (((a::z::l)++(l₃++(v::(b::o))++q++h))++l₄).Perm body := by
      unfold body
      apply List.perm_iff_count.mpr;intro j
      have := List.perm_iff_count.mp pe j
      have := List.perm_iff_count.mp pr j
      simp only [List.count_append,List.count_cons,List.count_nil] at *
      omega
    have room : Room G A P body r := ⟨_,by omega,(both.both (intake.1.wider am)).move move⟩
    refine ⟨room,fun pos => ⟨room,?_⟩⟩
    intro j hj
    exact (((Receives.wider hj am).keep both).move move).lower (by omega)
  by_cases zero : r=0
  · subst r;exact .inl ⟨rfl,fun _ e g0 => (work _ e g0).1⟩
  exact .inr ⟨Y,oneIndex sub intake.2,fun _ e g0 => (work _ e g0).2 (by omega)⟩

#print axioms Finish.Booking.slide
end WildCycles.Finish
