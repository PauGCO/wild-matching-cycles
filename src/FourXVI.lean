import CaseIIXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}

open Folds Track

/-- Four ordinary outsiders, one exceptional outsider. With one indirect
attachment fixed we seek two ordinary operations before the last move. -/
theorem growFour (nd : p.Nodup) (ord : ∀u∈p,P u) (sep : Sep P V)
    (incl : ∀z,J z → V z) (cap : Covered (3+M) (fun v => V v ∧ ¬J v))
    (low : ∀x∈p,DegreeV G V x 2) (sz : p.length=4) (pm : M≤1)
    (rich : M=1 → ∃y∈p,DegreeV G V y 3) (le : i≤2) :
    Attain G P V J p (3+M) i := by
  induction i with
  | zero => exact beginStage G nd ord cap
  | succ i ih =>
    obtain ⟨t,b,a,c,rfl,st⟩ := ih (by omega)
    obtain ⟨d,h,minimal⟩ := st.crew.minimum
    have f := st.alt h
    apply Classical.byContradiction
    intro stop
    have cost := f.crowd (v:=2-t.length) sep incl minimal stop low (by omega)
    have len := f.size
    have lim := h.limits
    have paid := f.paid
    have : t.length=1 := by
      by_cases zero : t.length=0
      · rw [zero] at cost
        have : d=0 := by omega
        simp [this] at cost
        omega
      omega
    have dz : d=0 := by omega
    subst d
    simp [this] at cost
    exact f.breach (v:=1) sep incl stop low (by omega) (by omega) (by omega)
      (rich (by omega))

def Helps (G : Game n) (P V J H : Nat → Prop) (p t : List Nat) (b a : Nat) :=
   ∃z, V z ∧ H z ∧ z∉t ∧ ∃c,Crew G P V J (t++p) b a c ∧ Useful G P V J p t b a c z

theorem Stage.blockH (st : Stage G P V J p t B b a c)
    (neg : ¬Helps G P V J H p t b a) (hv : V z) (hz : H z) (fz : z∉t) :
    Plain V J t z :=
  ⟨hv,fz,fun jz => neg ⟨z,hv,hz,fz,c,st.crew,.inl jz⟩⟩

theorem Stage.allOpen (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (neg : ¬Helps G P V J H p t b a)
    (l : Lead G P V J (t++p) b a c x j) (low : DegreeV G V x t.length)
    (blind : ¬Picks 1 (FreeR G V t x)) :
    ∀y∈p,∃d i,Lead G P V J (t++p) b a d y i ∧
      ∀z,V z → H z → z∉t → ¬G.red y z := by
  intro y hy
  have hit := allSpent (v:=0) low (by omega) blind
  obtain ⟨d,i,f,_⟩ := l.expose st.simple sep incl (fun _ z h => hit _ (st.spent sep z h))
    (List.mem_append.mpr (.inr hy)) (st.ordinary _ hy)
  exact ⟨d,i,f,fun z vz hz off e =>
    neg ⟨z,vz,hz,off,d,f.info.1,.inr ⟨_,_,f,st.blockH neg vz hz off,e⟩⟩⟩

theorem Stage.hot (st : Stage G P V J p t 4 b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (stop : ¬Attain G P V J p 4 (t.length+1))
    (low : ∀x∈p,DegreeV G V x 2) (len : t.length=2) (sz : p.length=4)
    (sup : Picks 5 (fun v => V v ∧ H v)) (neg : ¬Helps G P V J H p t b a) :
    ∃x j d,x∈p ∧ Lead G P V J (t++p) b a d x j ∧ ¬Picks 1 (FreeR G V t x) := by
  obtain ⟨d,h,mn⟩ := st.crew.minimum
  have f := st.alt h
  apply Classical.byContradiction
  intro none
  have cap : Covered 0 (fun z => Cold G V p t z ∧ ∃j,Lead G P V J (t++p) b a d z j) := by
    refine ⟨id,?_⟩
    rintro z ⟨⟨pz,bad⟩,j,l⟩
    exact False.elim (none ⟨z,j,d,pz,l,bad⟩)
  obtain ⟨z,⟨vz,hz⟩,off⟩ := has_extra sup (coverList t) (by omega)
  have := st.size
  exact neg ⟨z,vz,hz,off,d,h,.inr (f.saturated sep incl mn stop low (by omega) cap
    (by omega) (by omega) (st.blockH neg vz hz off))⟩

theorem Stage.uncovered (st : Stage G P V J p t B b a c)
    (sup : Picks 5 (fun v => V v ∧ H v)) (neg : ¬Helps G P V J H p t b a)
    (len : t.length=2) (bound : B+a≤6) :
    Covered 1 (fun z => Plain V J t z ∧ ¬H z) := by
  apply (pick_or_cover 1 _).resolve_left
  intro two
  have fresh := drop_set (p:=3) sup (coverList t) (by omega)
  have all := picks_join (W:=Plain V J t) fresh two
    (fun _ h e => e.2 h.1.2) (fun _ h => st.blockH neg h.1.1 h.1.2 h.2) (fun _ h => h.1)
  have := numBound all st.left (fun _ h => h)
  omega

#print axioms Finish.growFour
#print axioms Finish.Stage.allOpen
#print axioms Finish.Stage.hot
end WildCycles.Finish
