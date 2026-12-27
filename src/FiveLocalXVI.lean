import IndirectXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}
variable {M α L v₀ H₀ N : Nat} {H Q X : Nat → Prop} {l₁ l₂ t₁ t₂ : List Nat} {d₀ : Int}
variable {C : Tour n m G.blue} {I : Nat → Prop} {d : Nat}
open Critical Degree Folds Track

theorem growFive (nd : p.Nodup) (ord : ∀u∈p,P u) (sep : Sep P V)
    (incl : ∀z,J z → V z) (cap : Covered (3+M) (fun v => V v ∧ ¬J v))
    (low : ∀x∈p,DegreeV G V x 2) (sz : p.length=5) (pm : M≤1)
    (le : i≤2) :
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
    omega

def LastFive (G : Game n) (P V J H : Nat → Prop) (p : List Nat) :=
   ∃(t : List Nat) (b a c : Nat),t.length=2 ∧ t.Nodup ∧ (∀z∈t,V z) ∧ b≤5 ∧
     Crew G P V J (t++p) b a c ∧ ∃z,V z ∧ H z ∧ z∉t ∧ Useful G P V J p t b a c z

theorem doubleFive (ord : ∀u∈p,P u) (sz : p.length=5) (hx : x∈p)
    (jv : J v) (vv : V v) (hit : G.red x v) (hv : ¬H v) (jz : J z)
    (vz : V z) (ne : z≠v) (good : G.red x z)
    (spare : Picks 2 (fun u => V u ∧ H u ∧ J u)) :
    LastFive G P V J H p := by
  obtain ⟨u,⟨vu,hu,ju⟩,off⟩ := has_extra spare (one_cover z) (by decide)
  have f := (Rod.base G V J (ord _ hx)).pin vv jv hit
  have two := f.back.pin vz jz good
  have pe := List.perm_cons_erase hx
  have rest := Crew.bases G V J (p:=p.erase x) (P:=P)
    (fun _ e => ord _ (List.mem_of_mem_erase e))
  have t := pe.length_eq
  rw [sz,List.length_cons] at t
  refine ⟨[z,v],_,_,_,rfl,by simp [ne],?_,?_,(Crew.push two rest).perm ?_,
    u,vu,hu,?_,.inl ju⟩
  · intro l h;simp at h;rcases h with rfl|rfl;exact vz;exact vv
  · omega
  · apply List.perm_iff_count.mpr
    intro w
    have := List.perm_iff_count.mp pe w
    simp only [List.count_cons,List.count_append,List.count_reverse,List.count_nil] at *
    omega
  · simp [off,show u≠v from fun e => hv (e ▸ hu)]

theorem endFive (nd : p.Nodup) (ord : ∀u∈p,P u) (sep : Sep P V)
    (incl : ∀z,J z → V z) (cap : Covered (3+M) (fun v => V v ∧ ¬J v))
    (low : ∀x∈p,DegreeV G V x 2) (sz : p.length=5)
    (rich : ∃y∈p,DegreeV G V y 3) (sup : Picks (5+M) (fun v => V v ∧ H v)) (lim : M≤1) :
    LastFive G P V J H p := by
  obtain ⟨t,b,a,c,len,st⟩ := growFive (i:=2) (M:=M) nd ord sep incl cap low sz
    lim (by decide)
  have bd := st.paid
  have eq := st.size
  apply Classical.byContradiction
  intro neg
  have bad : ¬Helps G P V J H p t b a := by
    rintro ⟨z,vz,hz,off,d,h,f⟩
    exact neg ⟨t,b,a,d,len,(List.nodup_append.mp st.simple).1,st.positions,by omega,h,
      z,vz,hz,off,f⟩
  have fresh := drop_set (p:=3+M) sup (coverList t) (by omega)
  have all : ∀v,V v → ¬J v → H v ∧ v∉t := by
    intro v hv no
    have h := exhaustPick fresh cap (fun _ h =>
       ⟨h.1.1,(st.blockH bad h.1.1 h.1.2 h.2).2.2⟩) (by omega) ⟨hv,no⟩
    exact ⟨h.1.2,h.2⟩
  have spare : Picks 2 (fun u => V u ∧ H u ∧ J u) := by
    apply picks_mono (drop_set (p:=2) sup cap (by omega)) (Nat.le_refl _)
    exact fun _ h => ⟨h.1.1,h.1.2,Classical.byContradiction (fun n => h.2 ⟨h.1.1,n⟩)⟩
  have blind : ∀{x d j},Lead G P V J (t++p) b a d x j → ¬Picks 1 (FreeR G V t x) := by
    intro x d j l pk
    have px := st.ord sep l
    have skip : ∀z,V z → G.red x z → z∉t → ¬H z := by
      intro z vz r off hz
      exact bad ⟨z,vz,hz,off,d,l.info.1,.inr ⟨x,j,l,st.blockH bad vz hz off,r⟩⟩
    have anchor : ∀z,V z → G.red x z → J z := by
      intro z vz r
      apply Classical.byContradiction
      intro n
      obtain ⟨hz,off⟩ := all _ vz n
      exact skip _ vz r off hz
    obtain ⟨v,vv,off,hit⟩ := first_at pk (by decide)
    obtain ⟨z,⟨vz,h⟩,ne⟩ := has_extra (low _ px) (one_cover v) (by decide)
    exact neg (doubleFive ord sz px (anchor _ vv hit) vv hit (skip _ vv hit off)
      (anchor _ vz h) vz ne h spare)
  obtain ⟨x,l⟩ := st.crew.bare (by omega)
  obtain ⟨y,hy,deg⟩ := rich
  obtain ⟨_,_,f,_⟩ := st.allOpen sep incl bad l (by rw [len];exact low _ (st.ord sep l))
    (blind l) _ hy
  exact blind f (deg.left (by omega))

theorem finishFive (ord : ∀u∈p,P u) (nd : p.Nodup) (sep : Sep P V)
    (incl : ∀z,J z → V z) (al : FullList A s D) (ma : MatchTo G J A)
    (big : 5≤D) (ok : LastFive G P V J H p) :
    ∃(t : List Nat) (z : Nat),t.length=2 ∧ t.Nodup ∧ (∀z∈t,V z) ∧
       V z ∧ H z ∧ z∉t ∧ Receives G A P (s++(t++p)) (-1) z := by
  obtain ⟨t,b,a,c,len,nt,lab,lim,crew,z,vz,hz,off,choice⟩ := ok
  have simple : (t++p).Nodup := List.nodup_append.mpr ⟨nt,nd,by
    rintro u a v b rfl;exact sep _ (ord _ b) (lab _ a)⟩
  refine ⟨t,z,len,nt,lab,vz,hz,off,?_⟩
  rcases choice with jz|⟨x,j,l,hz⟩
  · have abs : z∉t++p := fun h =>
      (List.mem_append.mp h).elim off (fun e => sep _ (ord _ e) vz)
    exact (crew.accept ma simple sep incl al abs jz).lower (by omega)
  exact ((l.realize ma simple sep incl al).receives hz.2).lower (by omega)

#print axioms Finish.growFive
#print axioms Finish.endFive
end WildCycles.Finish
