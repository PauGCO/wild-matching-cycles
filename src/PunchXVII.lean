import MustXVII
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace WildCycles.Finish
open Split
variable {n b c a j k i l u v x y z f g e r w B : Nat} {G : Game n}
  {p q s h t : List Nat} {P V J Y : Nat → Prop} {R : Adj}

theorem Stage.augmentAt (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (vz : V z) (fresh : z∉t)
    (next : (J z ∧ ∃d,Crew G P V J (z::(t++p)) b (a+1) d) ∨
      (¬J z ∧ ∃d l,b=l+1 ∧ Crew G P V J (z::(t++p)) l a d)) :
    ∃b a c,Stage G P V J p (z::t) B b a c := by
  have nd : (z::(t++p)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,st.simple⟩
    exact fun h => (List.mem_append.mp h).elim fresh (fun g => sep _ (st.ordinary _ g) vz)
  have vs : ∀v∈z::t,V v := by
    intro v h
    rcases List.mem_cons.mp h with rfl|e
    · exact vz
    exact st.positions _ e
  have sub : ∀u,Plain V J (z::t) u → Plain V J t u ∧ u≠z := by
    rintro u ⟨g,f,h⟩
    exact ⟨⟨g,fun a => f (by simp [a]),h⟩,fun e => f (by simp [e])⟩
  have len := st.size
  have pd := st.paid
  have lim := st.slack
  rcases next with ⟨_,d,h⟩|⟨neg,d,l,eq,h⟩
  · refine ⟨b,a+1,d,h,nd,vs,st.ordinary,by simp;omega,by simp;omega,by simp;omega,?_⟩
    rw [show B+(a+1)-(z::t).length=B+a-t.length by simp;omega]
    exact restrict_cov st.left (fun u e => (sub _ e).1)
  have good : Plain V J t z := ⟨vz,fresh,neg⟩
  have ge : 0<B+a-t.length := by
    obtain ⟨f,cov⟩ := st.left
    obtain ⟨i,hi,_⟩ := cov _ good
    omega
  exact ⟨l,a,d,h,nd,vs,st.ordinary,by simp;omega,by simp;omega,by simp;omega,
    cutCover st.left good (by simp;omega) sub⟩

theorem Stage.unmatchedAt (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : Stopped G P V J p t B)
    (l : Lead G P V J (t++p) b a c x j) (hit : FreeR G V t x z) : Plain V J t z := by
  refine ⟨hit.1,hit.2.1,?_⟩
  intro jz
  obtain ⟨d0,e,h0,f0⟩ := st.augmentAt sep hit.1 hit.2.1 (.inl ⟨jz,l.install hit.1 jz hit.2.2⟩)
  exact stop _ _ _ _ f0

theorem Stage.noJoinAt (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : Stopped G P V J p t B)
    (prop : ∀{x y z},x≠y → R x z → R y z → Plain V J t z) :
    Block G P V J R (t++p) b a := by
  intro x y z d l ne h e eq crew
  have vz := prop ne h e
  obtain ⟨_,_,_,f0⟩ := st.augmentAt sep vz.1 vz.2.1 (.inr ⟨vz.2.2,d,l,eq,crew⟩)
  exact stop _ _ _ _ f0


variable {m M N F D : Nat} {C : Tour n m G.blue} {X I : Nat → Prop}

def Hit (G : Game n) (P V J : Nat → Prop) (p t : List Nat) (b a z : Nat) :=
    (J z ∧ z∉t++p) ∨ ∃x j i,Lead G P V J (t++p) b a i x j ∧ G.red x z

def ColdEnd (G : Game n) (P V J : Nat → Prop) (p t : List Nat) (b a c z : Nat) :=
   Cold G V p t z ∧ ∃j,Lead G P V J (t++p) b a c z j

def Enough (G : Game n) (C : Tour n m G.blue) (V Y : Nat → Prop) (t : List Nat) :=
   Covered 1 (fun z => V z ∧ z∉t ∧ ¬Y z) ∨
   ∃x y,C.Out x ∧ C.Out y ∧ Wild x y ∧ ∀i,V (C.v i) → C.v i∉t → Offer G C x y i → Y (C.v i)

theorem Enough.ring {U F0 : Nat → Prop} (h0 : Enough G C V Y t)
    (sub : ∀u,U u → u∉p → V u ∧ u∉t)
    (use : ∀u,V u → u∉t → Y u → F0 u) :
    Adequate G C (FreshIndex C U p) (fun j => F0 (C.v j)) := by
  rcases h0 with c0|⟨x,y,hx,hy,w0,r0⟩
  · exact oneIndex sub (restrict_cov c0
      (fun _ z0 => ⟨z0.1,z0.2.1,fun e => z0.2.2 (use _ z0.1 z0.2.1 e)⟩))
  refine .inr ⟨x,y,hx,hy,w0,?_⟩
  intro i hi h
  obtain ⟨l,r⟩ := sub _ hi.2.1 hi.2.2
  exact use _ l r (r0 _ l r h)

theorem Stage.coldPay (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (low : ∀x∈p,DegreeV G V x t.length)
    (out : ∀x∈p,C.Out x)
    (few : Covered u (fun x => x∈p ∧ ¬DegreeV G V x (t.length+1) ∧ mate x∉p)) :
    Enough G C V (Hit G P V J p t b a) t ∨ Covered u (ColdEnd G P V J p t b a c) := by
  by_cases pk : ∃x,ColdEnd G P V J p t b a c x ∧ ∃y∈p,mate y∈p
  · obtain ⟨x,⟨⟨hx,neg⟩,j,l⟩,y,hy,hy0⟩ := pk
    have see := allSpent (v:=0) (low _ hx) (by omega) neg
    have exp : ∀u∈p,∀v,G.red u v → Hit G P V J p t b a v := by
      intro u hu v hit
      obtain ⟨i0,j0,e,_⟩ := l.expose st.simple sep incl (fun _ h e => see _ (st.spent sep h e))
        (List.mem_append.mpr (.inr hu)) (st.ordinary _ hu)
      exact .inr ⟨_,_,_,e,hit⟩
    exact .inl (.inr ⟨_,_,out _ hy,out _ hy0,has_mate _,
      fun i _ _ h => h.elim (exp _ hy _) (exp _ hy0 _)⟩)
  right
  exact restrict_cov few (fun x h => ⟨h.1.1,fun e => h.1.2 (e.left (by omega)),
    fun e => pk ⟨x,h,_,h.1.1,e⟩⟩)

theorem Stage.tally (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (incl : ∀z,J z → V z) (mn : Least G P V J (t++p) b a c)
    (stop : Stopped G P V J p t B) (low : ∀x∈p,DegreeV G V x t.length)
    :
    let X := ColdEnd G P V J p t b a c
    Picks ((b-c)+(b+c-a)*(if c=0 then 0 else 1))
      (Seen G P V J (Bill G V J X t) (t++p) b a c) ∧
      (c=0 → Ledger G P V J X t (t++p) b a) := by
  intro X
  have apart : Sep X V := fun _ h => sep _ (st.ordinary _ h.1.1)
  have cut : Block G P V J (Bill G V J X t) (t++p) b a :=
    st.noJoinAt (R:=Bill G V J X t) sep stop (fun ne l r0 => (billBoth apart ne l r0).1.1)
  have hit : ∀{x j k},Lead G P V J (t++p) b a c x j →
      Picks k (FreeR G V t x) → Picks k (Bill G V J X t x) := by
    intro x j k l f0
    exact picks_mono f0 (by omega) (fun _ h => .inl ⟨st.unmatchedAt sep stop l h,h.2.2⟩)
  have each : ∀{x j},Lead G P V J (t++p) b a c x j → Picks 1 (Bill G V J X t x) := by
    intro x j l
    by_cases h : Picks 1 (FreeR G V t x)
    · exact hit l h
    exact unitPick (z:=x) (.inr ⟨rfl,⟨st.ord sep l,h⟩,j,l⟩)
  constructor
  · rw [←Nat.mul_one (b-c)]
    apply quota st.crew st.simple (billShared apart) cut
    intro x j l
    by_cases eq : c=0
    · simpa [eq] using each l
    by_cases f0 : j=0
    · subst j
      exact hit l ((low _ (st.ord sep l)).extra (st.two sep incl mn l (by omega)) (by simp [eq]))
    simpa [show 1-j=0 by omega] using each l
  rintro rfl
  exact ⟨st.crew,st.simple,apart,cut,each⟩

#print axioms Finish.Stage.tally
end WildCycles.Finish
