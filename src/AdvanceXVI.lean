import StageXVI
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B m D : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y A : Nat → Prop} {R : Adj}

def Least (G : Game n) (P V J : Nat → Prop) (q : List Nat) (b a c : Nat) :=
   ∀d,Crew G P V J q b a d → c≤d

theorem Crew.minimum (crew : Crew G P V J p b a c) :
    ∃d,Crew G P V J p b a d ∧ Least G P V J p b a d := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases h : Least G P V J p b a c
    · exact ⟨c,crew,h⟩
    unfold Least at h
    obtain ⟨d,f⟩ := Classical.not_forall.mp h
    obtain ⟨hd,hc⟩ := Classical.not_imp.mp f
    exact ih d (by omega) hd

theorem numBound (pick : Picks i P) (cov : Covered k Y) (sub : ∀z,P z → Y z) : i≤k := by
  apply Classical.byContradiction;intro contra
  obtain ⟨z,h,bad⟩ := has_extra pick cov (by omega)
  exact bad (sub z h)

theorem unitPick (h : P z) : Picks 1 P :=
  ⟨fun _ => z,fun _ _ => h,by intro i j hi hj;omega⟩

theorem Stage.ord (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (l : Lead G P V J (t++p) b a i x j) : x∈p :=
  (List.mem_append.mp l.info.2.2.1).resolve_left (fun e => sep _ l.info.2.1 (st.positions _ e))

theorem Stage.spent (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (h : x∈t++p) (vx : V x) : x∈t :=
  (List.mem_append.mp h).resolve_right (fun e => sep _ (st.ordinary _ e) vx)

theorem Stage.two (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (l : Lead G P V J (t++p) b a c x 0) (pos : 0<c) :
    Picks 2 (fun z => z∈t ∧ ¬G.red x z) := by
  obtain ⟨u,v,hu,hv,ju,jv,ne,h1,h2⟩ := l.misses pos st.simple sep incl mn
  exact picks_join (unitPick (P:=fun z => z=u) rfl) (unitPick (P:=fun z => z=v) rfl)
    (by rintro _ rfl e; exact ne e)
    (by rintro _ rfl;exact ⟨st.spent sep hu (incl _ ju),h1⟩)
    (by rintro _ rfl;exact ⟨st.spent sep hv (incl _ jv),h2⟩)

theorem Stage.crowd (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length+v≤w) :
    (b-c)*v+(b+c-a)*(if c=0 then 0 else 2) ≤ B+a-t.length := by
  refine numBound (quota (v:=v) (t:=if c=0 then 0 else 2) (R:=OpenR G V J t) st.crew st.simple sharedOpen (st.block sep stop) ?_)
    st.left (by rintro _ ⟨_,_,_,hz⟩;exact hz.1)
  intro x j l
  have deg := low _ (st.ord sep l)
  apply st.visible sep stop l
  by_cases h : c=0
  · simp [h];exact deg.left le
  by_cases e : j=0
  · subst j
    exact deg.extra (st.two sep incl mn l (by omega)) (by simp [h];omega)
  simp [show 1-j=0 by omega]
  exact deg.left le

theorem Stage.sharp (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length+v≤w)
    (tight : B+a-t.length≤(b-c)*v) (l : Lead G P V J (t++p) b a c x j) :
    ¬Picks (v+1) (FreeR G V t x) := by
  intro more
  have res := quota_lead (v:=v) (t:=1) l st.simple sharedOpen (st.block sep stop)
    (fun {_ _} f => st.visible sep stop f ((low _ (st.ord sep f)).left le)) (st.visible sep stop l more)
  have := numBound res st.left (by rintro _ ⟨_,_,_,hz⟩;exact hz.1)
  omega

theorem allSpent (deg : DegreeV G V x w) (le : t.length+v≤w)
    (tight : ¬Picks (v+1) (FreeR G V t x)) :
    ∀z∈t,G.red x z := by
  intro z hz
  apply Classical.byContradiction
  intro bad
  exact tight (deg.extra (i:=1) (unitPick (z:=z) ⟨hz,bad⟩) (by omega))

theorem Stage.breach (st : Stage G P V J p t B b a 0) (sep : Sep P V)
    (incl : ∀z,J z → V z) (stop : ¬ Attain G P V J p B (t.length+1))
    (low : ∀x∈p,DegreeV G V x w) (le : t.length+v≤w)
    (tight : B+a-t.length≤b*v) (lt : a<b)
    (rich : ∃y∈p,DegreeV G V y (w+1)) : False := by
  obtain ⟨x,l⟩ := st.crew.bare lt
  have t1 : B+a-t.length≤(b-0)*v := tight
  have hit := allSpent (low _ (st.ord sep l)) le (st.sharp sep stop low le t1 l)
  obtain ⟨y,hy,deg⟩ := rich
  obtain ⟨d,i,f,h⟩ := l.expose st.simple sep incl
    (fun _ hz vz => hit _ (st.spent sep hz vz)) (List.mem_append.mpr (.inr hy)) (st.ordinary _ hy)
  have := h rfl
  have eq : d=0 := by omega
  subst d
  exact st.sharp sep stop low le t1 f (deg.left (by omega))

#print axioms Finish.Crew.minimum
#print axioms Finish.Stage.crowd
#print axioms Finish.Stage.breach
end WildCycles.Finish
