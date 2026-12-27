import LightXVI
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace WildCycles.Finish
open Split Critical Degree Folds Track
variable {n b c a j k i l u v x y z f g e r w B m D d δ ρ σ T F M α L N : Nat} {G : Game n}
  {p q s h t o l₁ l₂ t₁ t₂ : List Nat} {P V J Y A H Q X U I Z : Nat → Prop} {R : Adj}
  {C : Tour n m G.blue} {d₀ d₁ : Int}

/-- Charge a weak vertex to itself. All other charges are actual red hits. -/
def Bill (G : Game n) (V J X : Nat → Prop) (t : List Nat) (x z : Nat) :=
  OpenR G V J t x z ∨ x=z ∧ X z

theorem billBoth (apart : Sep X V) (ne : x≠y)
    (l : Bill G V J X t x z) (r : Bill G V J X t y z) :
    OpenR G V J t x z ∧ OpenR G V J t y z := by
  rcases l with l|⟨rfl,h⟩ <;> rcases r with r|⟨rfl,k⟩
  · exact ⟨l,r⟩
  · exact False.elim (apart _ k l.1.1)
  · exact False.elim (apart _ h r.1.1)
  exact False.elim (ne rfl)

theorem billShared (apart : Sep X V) : Shared G P V (Bill G V J X t) := by
  intro x y z _ _ ne f g
  obtain ⟨l,r⟩ := billBoth apart ne f g
  exact ⟨l.1.1,l.2,r.2⟩

theorem Stage.billing (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (apart : Sep X V) (stop : ¬ Attain G P V J p B (t.length+1)) :
    Block G P V J (Bill G V J X t) (t++p) b a :=
  st.noJoin (R:=Bill G V J X t) sep stop (fun ne l r => (billBoth apart ne l r).1.1)

theorem billIn (f : Seen G P V J (Bill G V J X t) p b a c z) :
    Plain V J t z ∨ X z := by
  obtain ⟨_,_,_,h|h⟩ := f
  · exact .inl h.1
  exact .inr h.2

theorem billOut (apart : Sep X V) (f : Seen G P V J (Bill G V J X t) p b a c z)
    (vz : V z) : Seen G P V J (OpenR G V J t) p b a c z := by
  obtain ⟨x,j,l,h⟩ := f
  exact ⟨x,j,l,h.resolve_right (fun k => apart _ k.2 vz)⟩

theorem Stage.payable (st : Stage G P V J p t B b a c) (sep : Sep P V)
    (stop : ¬ Attain G P V J p B (t.length+1))
    (l : Lead G P V J (t++p) b a c x j) (apart : Sep X V)
    (regular : ¬X x → Picks (k+1) (FreeR G V t x))
    (weak : X x → Picks k (FreeR G V t x)) :
    Picks (k+1) (Bill G V J X t x) := by
  by_cases h : X x
  · exact picks_join (st.visible sep stop l (weak h)) (unitPick (P:=fun z => z=x) rfl)
      (by rintro _ a rfl;exact apart _ h a.1.1) (fun _ z => .inl z)
      (by rintro _ rfl;exact .inr ⟨rfl,h⟩)
  exact picks_mono (st.visible sep stop l (regular h)) (by omega) (fun _ t => .inl t)

theorem atMost (pk : Picks i P) (cov : Covered k Y) (sub : ∀z,P z → Y z)
    (le : k≤i+u) : Covered u (fun z => Y z ∧ ¬P z) := by
  apply (pick_or_cover _ _).resolve_left
  intro more
  have large := picks_join (W:=Y) pk more (fun _ p h => h.2 p) sub (fun _ z => z.1)
  have := numBound large cov (fun _ h => h)
  omega

/-- A certificate for a subcollection of the paths. It survives the removal
of an arbitrary path at a specified free end. -/
structure Ledger (G : Game n) (P V J X : Nat → Prop) (t p : List Nat)
    (b a : Nat) : Prop where
  crew : Crew G P V J p b a 0
  simple : p.Nodup
  apart : Sep X V
  block : Block G P V J (Bill G V J X t) p b a
  each : ∀{x j},Lead G P V J p b a 0 x j → Picks 1 (Bill G V J X t x)

theorem Ledger.total (L : Ledger G P V J X t p b a) :
    Picks b (Seen G P V J (Bill G V J X t) p b a 0) := by
  simpa using quota (v:=1) (t:=0) L.crew L.simple (billShared L.apart) L.block
    (by intro x j l;simpa using L.each l)

theorem Ledger.rest (L : Ledger G P V J X t p (b+1) (a+j))
    (pe : p.Perm (q++s)) (rod : Rod G P V J q x y 0 j) (rem : Crew G P V J s b a 0) :
    Ledger G P V J X t s b a :=
  ⟨rem,(List.nodup_append.mp (pe.nodup L.simple)).2.1,L.apart,
    Block.rest (Block.swap (@L.block) pe) rod,fun {_ _} f => L.each ((f.more rod).move pe.symm)⟩

theorem Ledger.tight (L : Ledger G P V J X t p b a)
    (cov : Covered b (fun z => Plain V J t z ∨ X z))
    (l : Lead G P V J p b a 0 x j) : ¬Picks 2 (Bill G V J X t x) := by
  intro more
  have h := quota_lead (v:=1) (t:=1) l L.simple (billShared L.apart) L.block L.each more
  have := numBound h cov (fun _ z => billIn z)
  omega

#print axioms Finish.Ledger.tight
end WildCycles.Finish
