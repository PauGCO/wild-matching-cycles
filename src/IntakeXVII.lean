import SettleXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

theorem Lead.partition (f0 : Lead G P V J p b a c x j) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z)
    (lab : ∀z∈s,A z) (guard : ∀z,A z → mate z∈p → z∈s) :
    Loose G A P (s++p) ((s.length:Int)-b) x := by
  obtain ⟨t,h,g0⟩ := f0.place ma nd sep incl
  obtain ⟨l,pe⟩ := removeSub h.simple (s:=s)
    (fun _ z => guard _ (h.labels _ z).1 (h.labels _ z).2)
  have := pe.length_eq
  rw [List.length_append,h.length] at this
  have mem : ∀u∈l,A u := fun _ e => lab _ (pe.mem_iff.mpr (List.mem_append.mpr (.inr e)))
  rw [show (↑s.length:Int)-b=(↑a-↑b)+l.length by omega]
  exact (g0.collect (anchors G P mem)).move (finishPerm pe p)

/-- All but at most one unused position can receive an outside contact. -/
def Intake (G : Game n) (A P V : Nat → Prop) (t p : List Nat) (d : Int) :=
  Lay G A P p d ∧ Covered 1 (fun z => V z ∧ z∉t ∧ ¬Receives G A P p (d-1) z)

theorem Crew.intake (f0 : Crew G P V J p b a c) (ma : MatchTo G J A)
    (nd : p.Nodup) (sep : Sep P V) (incl : ∀z,J z → V z)
    (lab : ∀z∈s,A z) (guard : ∀z,A z → mate z∈p → z∈s)
    (port : ∀z,J z → z∉t → mate z∈s) (clean : ∀z,V z → z∈p → z∈t)
    (cov : Covered 1 (fun z => V z ∧ z∉t ∧ ¬J z ∧
        ¬∃x j,Lead G P V J p b a c x j ∧ G.red x z)) :
    Intake G A P V t (s++p) ((s.length:Int)-b) := by
  refine ⟨f0.partition ma nd sep incl lab guard,restrict_cov cov ?_⟩
  rintro z ⟨vz,off,fail⟩
  refine ⟨vz,off,?_,?_⟩
  · intro jz
    have e := port z jz off
    have al := (ma.hit _ jz).1
    have back : ∀u,A u → mate u∈p → u∈s.erase (mate z) := by
      intro u h t0
      have ne : u≠mate z := fun eq => off (clean _ vz (by simpa only [eq,mate_back] using t0))
      exact (List.mem_erase_of_ne ne).mpr (guard _ h t0)
    have lay := f0.partition ma nd sep incl (fun _ e => lab _ (List.mem_of_mem_erase e)) back
    have sz : (s.erase (mate z)).length+1=s.length := (List.perm_cons_erase e).length_eq.symm
    apply fail
    apply Receives.lower ((Receives.anchor lay al (ma.hit _ jz).2).move
      ((List.perm_cons_erase e).symm.append_right _))
    omega
  rintro ⟨x,j,l,hz⟩
  exact fail (((l.partition ma nd sep incl lab guard).receives hz).lower (by omega))

theorem Intake.supply (in0 : Intake G A P V t p d₀) (sub : ∀z,A z → Y z)
    (sc : (r:Int)≤d₀-1) : Supply G Y P (fun z => Receives G A P p (d₀-1) z) p r :=
  ⟨⟨d₀,by omega,in0.1.wider sub⟩,fun _ e => (e.wider sub).lower sc⟩

theorem oneIndex (sub : ∀z,V z → z∉t → U z ∧ z∉o)
    (cap : Covered 1 (fun z => U z ∧ z∉o ∧ ¬Y z)) :
    Adequate G C (FreshIndex C V t) (fun j => Y (C.v j)) := by
  apply Or.inl
  apply (pick_or_cover _ _).resolve_left
  intro two
  obtain ⟨x,y,hx,hy,ne⟩ := two_points two (by omega)
  obtain ⟨f0,h⟩ := cap
  obtain ⟨i,hi,ei⟩ := h _ ⟨(sub _ hx.1.2.1 hx.1.2.2).1,(sub _ hx.1.2.1 hx.1.2.2).2,hx.2⟩
  obtain ⟨j,hj,ej⟩ := h _ ⟨(sub _ hy.1.2.1 hy.1.2.2).1,(sub _ hy.1.2.1 hy.1.2.2).2,hy.2⟩
  exact ne (C.simple _ _ hx.1.1 hy.1.1 (ei.symm.trans ((congrArg f0 (by omega : i=j)).trans ej)))

def Arm (G : Game n) (A P : Nat → Prop) (z : Nat) (p : List Nat) (j : Int) :=
  ∃x y,G.red x z ∧ Side A P y j ∧ Run (Link G) x p y

/-- Take one contact, leaving at most one absent position in the rest. -/
def Plucked (G : Game n) (A P V : Nat → Prop) (t p : List Nat) (z : Nat) (d : Int) :=
  ∃q s u v, (q++s).Perm p ∧ Arm G A P z q u ∧ Intake G A P V (z::t) s v ∧ d≤u+v

#print axioms Finish.Crew.intake
#print axioms Finish.oneIndex
end WildCycles.Finish
