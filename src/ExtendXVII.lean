import HalfXVII
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}
variable {a₁ a₂ x₁ x₂ : Nat} {s₁ s₂ : List Nat}

/-- If the exceptional endpoint is opened, moving a last reserve incidence
to it and advancing into it are the two operations we need. -/
theorem Arm.merge (arm : Arm G A P v q 1) (lay : Lay G A P o d₀)
    (pe : (q++(o++s)).Perm p) (take : Receives G A P s d₁ v) :
    Room G A P (v::p) (d₀+d₁+1) := by
  obtain ⟨x,y,j,l,f0,k0,red,sy,run,rest,pr,score⟩ := take
  obtain ⟨u,w0,rv,sw,rn⟩ := arm
  have piece : Piece G A P (l.reverse++v::q) j :=
    ⟨y,w0,j,1,_,sy,sw,(run.turn (flipLink G)).concat (x:=v)
      (fun _ => red) (.push (fun _ => G.rsymm _ _ rv) rn),.refl _,by omega⟩
  refine ⟨_,by omega,((lay.both rest).add piece).move ?_⟩
  apply List.perm_iff_count.mpr;intro z
  have := List.perm_iff_count.mp pe z
  have := List.perm_iff_count.mp pr z
  simp only [List.count_cons,List.count_append,List.count_reverse] at *;omega

def Outlet17 (G : Game n) (A P : Nat → Prop) (r v : Nat) (l f0 : List Nat) :=
  Receives G A P l r v ∧
   (Receives G A P f0 r v → Room G A P (v::l) (r+1))

theorem outlet (arm : Arm G A P v q 1) (lay : Lay G A P o d₀)
    (pe : (q++(o++s)).Perm p) (base : Lay G A P s d₁)
    (score : (r:Int)≤d₁) (pos : 0≤d₀) : Outlet17 G A P r v p s := by
  constructor
  · obtain ⟨x,y,red,sy,run⟩ := arm
    exact ⟨_,_,_,_,_,_,red,sy,run,lay.both base,pe,by omega⟩
  intro take
  obtain ⟨_,h0,h2⟩ := arm.merge lay pe take
  exact ⟨_,by omega,h2⟩

theorem receiveAt {U : Nat → Prop}
    (cr : Crew G P U J p b a c) (ma : MatchTo G J Y) (al : FullList Y s D)
    (nd : p.Nodup) (sep : Sep P U) (incl : ∀u,J u → U u)
    (sub : ∀u,Y u → A u) (en : b+1+r≤D)
    (hit : (J v ∧ v∉p) ∨ ∃x j i,Lead G P U J p b a i x j ∧ G.red x v) :
    Receives G A P (s++p) r v := by
  rcases hit with ⟨jv,off⟩|⟨_,_,_,l,h⟩
  · exact ((cr.accept ma nd sep incl al off jv).wider sub).lower (by omega)
  exact (((l.realize ma nd sep incl al).receives h).wider sub).lower (by omega)

theorem reduceMiss (cov : Covered 3 (fun z => V z ∧ z∉t ∧ ¬Y z))
    (pool : Picks 2 (fun z => V z ∧ z∉t ∧ H z))
    (none : ∀z,V z → z∉t → H z → ¬Y z) :
    Covered 1 (fun z => V z ∧ z∉t ∧ ¬(Y z ∨ H z)) := by
  apply restrict_cov (atMost pool cov (fun _ z0 => ⟨z0.1,z0.2.1,none _ z0.1 z0.2.1 z0.2.2⟩)
    (u:=1) (by omega))
  rintro z ⟨vz,off,fail⟩
  exact ⟨⟨vz,off,fun e => fail (.inl e)⟩,fun e => fail (.inr e.2.2)⟩

def ContactAt (G : Game n) (P V J : Nat → Prop) (p : List Nat) (b a z : Nat) :=
   (J z ∧ z∉p) ∨ ∃x j i,Lead G P V J p b a i x j ∧ G.red x z

theorem Ledger.miss3 (f0 : Ledger G P V J X t p b a)
    (clean : ∀z,V z → z∈p → z∈t)
    (cov : Covered (b+3) (fun z => Plain V J t z ∨ X z)) :
    Covered 3 (fun z => V z ∧ z∉t ∧ ¬ContactAt G P V J p b a z) := by
  apply restrict_cov (atMost f0.total cov (fun _ z => billIn z) (u:=3) (by omega))
  rintro z ⟨vz,off,bad⟩
  refine ⟨.inl ⟨vz,off,fun e => bad (.inl ⟨e,fun h => off (clean _ vz h)⟩)⟩,fun e => ?_⟩
  obtain ⟨x,j,l,hz⟩ := billOut f0.apart e vz
  exact bad (.inr ⟨_,_,_,l,hz.2⟩)

#print axioms Finish.Ledger.miss3
end WildCycles.Finish
