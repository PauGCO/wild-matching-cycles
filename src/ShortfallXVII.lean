import PunchXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

def Miss (G : Game n) (P V J : Nat → Prop) (p t : List Nat) (b a z : Nat) :=
   V z ∧ z∉t ∧ ¬Hit G P V J p t b a z

theorem Stage.shortfall (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : Stopped G P V J p t B) (low : ∀x∈p,DegreeV G V x t.length)
    (out : ∀x∈p,C.Out x)
    (few : Covered u (fun x => x∈p ∧ ¬DegreeV G V x (t.length+1) ∧ mate x∉p))
    (af : a≤b) (bound : B+a-t.length+u≤b+2) :
    Enough G C V (Hit G P V J p t b a) t ∨
    (B+a-t.length+u=b+2 ∧ Covered 2 (Miss G P V J p t b a) ∧
      (a<b → ∃X, Ledger G P V J X t (t++p) b a ∧
        Covered (b+2) (fun z => Plain V J t z ∨ X z) ∧
        ∀{x j},Lead G P V J (t++p) b a 0 x j → ¬Picks 2 (FreeR G V t x))) := by
  rcases st.coldPay sep incl low out few with ok|cold
  · exact .inl ok
  let X := ColdEnd G P V J p t b a c
  let Y := fun z => Plain V J t z ∨ X z
  have cap : Covered (B+a-t.length+u) Y := st.left.add cold
  obtain ⟨pick,ld⟩ := st.tally sep incl mn stop low
  have apart : Sep X V := fun _ h => sep _ (st.ordinary _ h.1.1)
  have miss : ∀z,Miss G P V J p t b a z →
      Y z ∧ ¬Seen G P V J (Bill G V J X t) (t++p) b a c z := by
    rintro z ⟨vz,off,fail⟩
    refine ⟨.inl ⟨vz,off,fun e => fail (.inl ⟨e,fun h => off (st.spent sep h vz)⟩)⟩,?_⟩
    intro e
    obtain ⟨x,j,l,hz⟩ := billOut apart e vz
    exact fail (.inr ⟨_,_,_,l,hz.2⟩)
  have := st.crew.limits
  have last : Covered 2 (Miss G P V J p t b a) :=
    restrict_cov (atMost pick cap (fun _ z => billIn z) (u:=2) (by split <;> omega)) miss
  rcases pick_or_cover 1 (Miss G P V J p t b a) with two|one
  · have total := picks_join (W:=Y) pick two (fun _ h e => (miss _ e).2 h)
      (fun _ e => billIn e) (fun _ e => (miss _ e).1)
    have cost := numBound total cap (fun _ h => h)
    refine .inr ⟨by split at cost <;> omega,last,?_⟩
    intro gap
    have eq : c=0 := by split at cost <;> omega
    subst c
    have l0 := ld rfl
    refine ⟨X,l0,cap.weaken bound,?_⟩
    intro x j l more
    have bonus : Picks (1+1) (Bill G V J X t x) :=
      picks_mono more (by omega) (fun _ e => .inl ⟨st.unmatchedAt sep stop l e,e.2.2⟩)
    have plus := quota_lead (v:=1) (t:=1) l st.simple (billShared apart)
      (@l0.block) l0.each bonus
    have all := picks_join (W:=Y) plus two (fun _ h e => (miss _ e).2 h)
      (fun _ e => billIn e) (fun _ e => (miss _ e).1)
    have := numBound all cap (fun _ h => h)
    omega
  exact .inl (.inl one)

theorem Hit.receive (h0 : Hit G P V J p t b a z)
    (cr : Crew G P V J (t++p) b a c) (ma : MatchTo G J A)
    (nd : (t++p).Nodup) (sep : Sep P V) (incl : ∀z,J z → V z) (al : FullList A s D) :
    Receives G A P (s++(t++p)) ((D:Int)-b-1) z := by
  rcases h0 with ⟨jz,off⟩|⟨x,j,i,l,hz⟩
  · exact cr.accept ma nd sep incl al off jz
  exact ((l.realize ma nd sep incl al).receives hz).lower (by omega)

/-- A spent position plus an offer is still available after any legal
change of path system. -/
theorem localMove
    (stop : ¬Stopped G P V J p t B) : ∃z b a c,Stage G P V J p (z::t) B b a c ∧
      z∉t ∧ V z := by
  obtain ⟨z,e⟩ := Classical.not_forall.mp stop
  obtain ⟨b,e⟩ := Classical.not_forall.mp e
  obtain ⟨a,e⟩ := Classical.not_forall.mp e
  obtain ⟨c,e⟩ := Classical.not_forall.mp e
  have next := Classical.byContradiction e
  exact ⟨_,_,_,_,next,(List.nodup_cons.mp (List.nodup_append.mp next.simple).1).1,
    next.positions _ (by simp)⟩

#print axioms Finish.Stage.shortfall
end WildCycles.Finish
