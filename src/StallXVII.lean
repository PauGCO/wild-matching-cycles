import LedgerXVII
import SpaceXVI
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

theorem Stage.rigid (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (rich : ∀x∈p,¬X x → DegreeV G V x (w+1))
    (late : t.length≤w+1)
    (live : ∀{x j},Lead G P V J (t++p) b a c x j → ¬X x → Picks 1 (FreeR G V t x))
    (apart : Sep X V) (cov : Covered b (fun z => Plain V J t z ∨ X z))
    (space : a<b) : Ledger G P V J X t (t++p) b a := by
  have each : ∀{x j},Lead G P V J (t++p) b a c x j → Picks 1 (Bill G V J X t x) :=
    fun {_ _} f => st.payable (k:=0) sep stop f apart (live f)
      (fun _ => ⟨id,by intro i h;omega,by intro i j h;omega⟩)
  have cut : Block G P V J (Bill G V J X t) (t++p) b a := st.billing sep apart stop
  by_cases zero : c=0
  · subst c;exact ⟨st.crew,st.simple,apart,cut,each⟩
  have total := quota (v:=1) (t:=1) st.crew st.simple (billShared apart) cut (by
    intro x j l
    by_cases h : j=0
    · subst j
      have m := st.two sep incl mn l (by omega)
      have ox := st.ord sep l
      exact st.payable (k:=1) sep stop l apart
        (fun e => (rich _ ox e).extra m (by omega)) (fun _ => (low _ ox).extra m (by omega))
    simpa [show 1-j=0 by omega] using each l)
  have := numBound total cov (fun _ z => billIn z)
  have := st.crew.limits
  omega

theorem shrinkMiss (deg : DegreeV G V x w) (hz : z∈o) (miss : ¬G.red x z)
    (le : k+o.length≤w+1) : DegreeV G (LeftV V o) x k := by
  have h := deg.extra (t:=o) (k:=k) (unitPick (z:=z) ⟨hz,miss⟩) (by omega)
  exact picks_mono h (by omega) (fun _ d => ⟨⟨d.1,d.2.1⟩,d.2.2⟩)

theorem Stage.seeCap (st : Stage G P (LeftV V o) J p t B b a 0)
    (sep : Sep P (LeftV V o)) (stop : ¬ Attain G P (LeftV V o) J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (rich : ∀x∈p,¬X x → DegreeV G V x (w+1))
    (le : t.length+o.length=w) (L0 : Ledger G P (LeftV V o) J X t (t++p) b a)
    (cov : Covered b (fun z => Plain (LeftV V o) J t z ∨ X z))
    (l : Lead G P (LeftV V o) J (t++p) b a 0 x j) (hz : z∈o) : G.red x z := by
  apply Classical.byContradiction
  intro miss
  have ox := st.ord sep l
  exact L0.tight cov l (st.payable (k:=1) sep stop l L0.apart
    (fun e => (shrinkMiss (k:=t.length+2) (rich _ ox e) hz miss (by omega)).left (by omega))
    (fun _ => (shrinkMiss (k:=t.length+1) (low _ ox) hz miss (by omega)).left (by omega)))

theorem Stock.leftCount (res : Stock G C P r s) : Covered r (fun x => x∈s ∧ mate x<x) := by
  induction res with
  | none => exact ⟨id,by simp⟩
  | @next x y r s _ _ w _ _ _ ih =>
    have h := mate_unique (has_mate x) w
    have e : mate y=x := by rw [←h,mate_back]
    apply restrict_cov (ih.add (one_cover (max x y)))
    rintro z ⟨hz,lt⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · right;omega
    rcases List.mem_cons.mp hz with rfl|hz
    · right;omega
    exact .inl ⟨hz,lt⟩

/-- The active list has no internal pairs. Its non-spokes have a bounded
cover. In fact every loose position is paired to the active list. -/
theorem Prepared.exhaust (o0 : Prepared G C A P V Q H p q k D N w M u)
    (win : Window n m k d D g w u) (res : Stock G C P r s)
    (pe : p.Perm (s++l₁)) (eq : r+N+u=g)
    (none : ∀x∈l₁, mate x∉l₁) :
    (∀x∈l₁, ¬P (mate x)) ∧ ∀z,V z → ¬A (mate z) → mate z∈l₁ := by
  have f0 := o0.data
  have inv := f0.ordinary.change pe
  have act : ∀x∈l₁,P x := fun _ h => (inv.exacts _).mp (List.mem_append.mpr (.inr h))
  have iso : ∀x∈l₁,¬P (mate x) := by
    intro x hx b0
    have mem := (inv.exacts _).mpr b0
    have inS := (List.mem_append.mp mem).resolve_right (none _ hx)
    have same := res.stable _ inS
    rw [mate_back] at same
    exact (List.nodup_append.mp inv.simple).2.2 _ same _ hx rfl
  refine ⟨iso,?_⟩
  intro z vz neg
  have pz : ¬P z := fun a0 => f0.regions.vx _ vz (.inr a0)
  have az : ¬A z := fun h => f0.regions.av _ h vz
  let T0 := fun x => P x ∨ x=z
  have pk := picks_join (W:=T0) o0.pc.1 (unitPick (P:=fun x => x=z) rfl)
    (by rintro _ a0 rfl;exact pz a0) (fun _ h => .inl h) (fun _ h => .inr h)
  have bd : ∀x,A x ∨ T0 x → x<2*((n+1)/2) := by
    intro x hx
    have : x<n := by
      rcases hx with h|h|rfl
      · exact f0.regions.ba _ h
      · exact (o0.out _ h).1
      exact f0.regions.bv _ vz
    omega
  have bal := balances win
  have shift := win.shift
  have sm := f0.small
  have over := pair_stock (j:=r+1) f0.anchors.1 pk
    (by rintro _ ha (h|rfl);exact f0.regions.ax _ ha (.inr h);exact az ha)
    bd (by
      rintro x ha (h|h|h)
      · exact o0.iso _ ha (.inl h)
      · exact o0.iso _ ha (.inr h)
      exact neg (by rw [←h,mate_back];exact ha)) (by omega)
  obtain ⟨x,⟨hx,hy,lt⟩,fail⟩ := has_extra over res.leftCount (by omega)
  have off : x∉s := fun h => fail ⟨h,lt⟩
  rcases hx with hx|rfl
  · have hl := (List.mem_append.mp ((inv.exacts _).mpr hx)).resolve_left off
    have e := hy.resolve_left (iso _ hl)
    rw [←e,mate_back];exact hl
  have hm := hy.resolve_right (by omega)
  exact (List.mem_append.mp ((inv.exacts _).mpr hm)).resolve_left
    (fun h => off (by simpa only [mate_back] using res.stable _ h))

#print axioms Finish.Stage.rigid
#print axioms Finish.Prepared.exhaust
end WildCycles.Finish
