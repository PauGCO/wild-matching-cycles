import ReleaseXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

theorem Booking.before (bk : Booking G A V Q N D a b x y z o s)
    (f0 : Reserve G C A P V Q H p q l₁ l₂ k D N w M u d g r)
    (ind : 0<M → o=[])
    (st : Stage G P (LeftV V (z::o)) (Ports (LeftV V (z::o)) s) l₂ t (w+M) B i c)
    (len : t.length+(z::o).length+1=w) : Has n (2*k+d) G.red := by
  let U := LeftV V (z::o)
  let J := Ports U s
  have sep : Sep P U := fun _ h e => f0.src.data.regions.vx _ e.1 (.inr h)
  have incl : ∀j,J j → U j := fun _ e => e.1
  have := f0.count
  have lim := bk.details.2.2.2.2.1
  have := st.size
  have := st.paid
  obtain ⟨_,_,_,lo,_⟩ := f0.active
  by_cases stop : Attain G P U J l₂ (w+M) (t.length+1)
  · obtain ⟨t0,_,_,_,eq,next⟩ := stop
    exact bk.atWidth f0 next (by omega)
  have grad : ∀j∈l₂,DegreeV G U j (t.length+1) :=
    fun _ e => shrink (lo _ e) _ (by omega)
  obtain ⟨c0,cr,mn⟩ := st.crew.minimum
  have tmp := st.alt cr
  have cost := tmp.crowd (v:=1) sep incl mn stop grad (by omega)
  have le : w+M+i-t.length≤B+2 := by omega
  have eq : c0=0 := by
    have := cr.limits
    have : 1≤(z::o).length := by simp
    split at cost <;> omega
  subst c0
  have each : ∀{u j},Lead G P U J (t++l₂) B i 0 u j → Picks 1 (OpenR G U J t u) :=
    fun {_ _} f1 => tmp.visible sep stop f1 ((grad _ (tmp.ord sep f1)).left (by omega))
  have bl : Block G P U J (OpenR G U J t) (t++l₂) B i := st.block sep stop
  have pool : Picks 3 (fun v => U v ∧ v∉t ∧ H v) := by
    apply picks_mono (drop_set (p:=3) f0.src.data.common
      ((coverList t).add (coverList (z::o))) (by omega)) (by omega)
    exact fun _ e => ⟨⟨f0.src.data.sub _ e.1,fun v => e.2 (.inr v)⟩,fun v => e.2 (.inl v),e.1⟩
  by_cases zero : o=[]
  · obtain ⟨v,hv,off,hh,good⟩ := hookThree cr st.simple bl each pool st.left le
    subst o
    let J0 := Ports U (b::s)
    have inc : ∀v,J v → J0 v := fun _ e => ⟨e.1,.tail _ e.2⟩
    have next : Stage G P U J0 l₂ t (w+M) B i 0 :=
      ⟨cr.lift (fun _ e => e) inc,st.simple,st.positions,st.ordinary,st.size,st.paid,st.slack,
        restrict_cov st.left (fun _ e => ⟨e.1,e.2.1,fun h => e.2.2 (inc _ h)⟩)⟩
    refine bk.half.catchAll f0 next (by simp at len;omega) hh hv off ?_
    rcases good with h|⟨u0,j0,l,hz⟩
    · exact .inl ⟨inc _ h,fun e => off (st.spent sep e hv)⟩
    exact .inr ⟨u0,j0,_,l.lift (fun _ e => e) inc,hz⟩
  have eqM : M=0 := by by_cases pos : 0<M;exact False.elim (zero (ind pos));omega
  obtain ⟨w0,rfl⟩ : ∃w0,o=[w0] := by
    cases o with
    | nil => contradiction
    | cons w0 rest =>
      have e := List.eq_nil_of_length_eq_zero (l:=rest) (by simp only [List.length_cons] at lim;omega)
      subst rest;exact ⟨_,rfl⟩
  simp only [List.length_cons,List.length_nil] at len
  have cap : w+M+i-t.length≤B+1 := by omega
  have see : ∃u0 j,Lead G P U J (t++l₂) B i 0 u0 j ∧ (G.red u0 w0 ∨ G.red u0 z) := by
    apply Classical.byContradiction
    intro neg
    have extra := quota (v:=3) (t:=0) cr st.simple sharedOpen bl (by
      intro u0 j l
      rw [show 3+(1-j)*0=3 by omega]
      apply tmp.visible sep stop l
      have pk := (lo _ (tmp.ord sep l)).left (t:=t) (k:=3) (by omega)
      apply picks_mono pk (by omega)
      intro v e
      refine ⟨⟨e.1,?_⟩,e.2⟩
      intro mem
      simp at mem;rcases mem with rfl|rfl
      · exact neg ⟨_,_,l,.inr e.2.2⟩
      exact neg ⟨_,_,l,.inl e.2.2⟩)
    have := numBound extra st.left (by rintro _ ⟨_,_,_,h⟩;exact h.1)
    omega
  obtain ⟨u0,j,lead,h|h⟩ := see
  · exact bk.pay f0 tmp (by omega) cap pool bl each lead h
  have same : LeftV V [z,w0]=LeftV V [w0,z] := by
    funext j0;unfold LeftV;simp [or_comm]
  simp only [J,U,same] at tmp pool bl each lead
  exact bk.reverse.pay f0 tmp (by omega) cap pool bl each lead h

#print axioms Finish.Booking.before
end WildCycles.Finish
