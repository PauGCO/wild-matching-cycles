import JointAnchors
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

variable {D : Nat} {c : Tour n m J.blue}

def Contact (J : Game n) (c : Tour n m J.blue) (x y v : Nat) :=
  Rest c (After J c x) v ∧ J.red y v

def ExceptionalBase (J : Game n) (c : Tour n m J.blue) (x y : Nat) :=
  c.Out y ∧ ∃i,Mask J c x i ∧ J.blue y (c.v (step m i))

/-- The extra unit is justified by deleting exactly one blue contact in A.
The proof is valid even when this particular contact is wild. -/
theorem reliable_count (hy : ExceptionalBase J c x y) (large : 1≤D)
    (cx : Covered D (Mask J c x)) (cy : Covered D (Mask J c y))
    (room : 2*D+r≤m) : Picks (r+1) (Contact J c x y) := by
  obtain ⟨oy,i,hi,blue⟩ := hy
  have sp : Spoke J c y (c.v (step m i)) := ⟨⟨_,step_lt hi.1,rfl⟩,blue⟩
  have reduced := (spokes_cov c cy).erase sp
  have A : Covered D (After J c x) := cx.map (fun j => c.v (step m j))
  have inC : Picks m (InTour c) := ⟨c.v,fun i hi => ⟨i,hi,rfl⟩,c.simple⟩
  apply picks_mono (drop_set (p:=r+1) inC (A.add reduced) (by omega)) (Nat.le_refl _)
  rintro v ⟨hv,off⟩
  have no : ¬After J c x v := fun h => off (.inl h)
  refine ⟨⟨hv,no⟩,J.otherwise oy.1 hv.bd (oy.ne hv) ?_⟩
  exact fun b => off (.inr ⟨⟨hv,b⟩,fun e => no ⟨i,hi,e.symm⟩⟩)

theorem common_H (hx : c.Out x) (no : ¬ Has n (m+1) J.blue) (hy : ExceptionalBase J c x y)
    (hj : Mask J c x j) : Contact J c x y (Hpos (J:=J) c j) := by
  obtain ⟨oy,i,hi,b⟩ := hy
  have stop : Stuck J c := fun ⟨U,_⟩ => no ⟨U⟩
  have ne : x≠y := by intro h;subst y;exact no_next c stop hx hi b
  have v := twin c stop hx hj
  exact ⟨v,J.otherwise oy.1 v.1.bd (oy.ne v.1) (no_cross c no hx oy ne hi hj b)⟩

abbrev Choice (J : Game n) (c : Tour n m J.blue) (x y : Nat) :=
  Edge J c x (Contact J c x y)

/-- Pick two distinct red paths of length two to distinct anchors. The
alternative covers the exact equality case at the common position.
This also allows y=z, with two sides on a single exceptional base. -/
theorem choice_or_pin (hx : c.Out x) (no : ¬ Has n (m+1) J.blue)
    (cap : Cap J m r) (many : Picks D (Mask J c x)) (big : 4≤D)
    (top : ∀u,c.Out u → Covered D (Mask J c u)) (room : 2*D+r≤m)
    (hy : ExceptionalBase J c x y) (hz : ExceptionalBase J c x z) :
    Compatible (Choice J c x y) (Choice J c x z) ∨
      (m=2*D+r ∧ ∃v,(∀i u,Choice J c x y i u ∨ Choice J c x z i u → u=v) ∧
        Covered (r+1) (Contact J c x y) ∧ Covered (r+1) (Contact J c x z)) := by
  have stop : Stuck J c := fun ⟨U,_⟩ => no ⟨U⟩
  have four := picks_mono (Q:=Mask J c x) many big (fun _ h => h)
  have every : ∀b,ExceptionalBase J c x b → AvoidsTwo (Choice J c x b) := by
    intro b hb
    exact three_choices hx stop cap four (fun _ h => h.1)
      (reliable_count hb (by omega) (top _ hx) (top _ hb.1) room)
      (fun _ h => common_H hx no hb h)
  have one : AvoidsOne (Choice J c x y) := by
    intro a
    obtain ⟨i,u,h,ne,_⟩ := every _ hy a a
    exact ⟨i,u,h,ne⟩
  by_cases ok : Compatible (Choice J c x y) (Choice J c x z)
  · exact .inl ok
  obtain ⟨v,pin⟩ := one_column one (every _ hz) ok
  have left : Covered (r+1) (Contact J c x y) :=
    column_bound hx stop cap four (fun _ h => h.1) (fun _ h => common_H hx no hy h)
      (fun i u h => pin i u (.inl h))
  have right : Covered (r+1) (Contact J c x z) :=
    column_bound hx stop cap four (fun _ h => h.1) (fun _ h => common_H hx no hz h)
      (fun i u h => pin i u (.inr h))
  refine .inr ⟨?_,v,pin,left,right⟩
  by_cases large : 2*D+(r+1)≤m
  · have hits := reliable_count hy (by omega) (top _ hx) (top _ hy.1) large
    obtain ⟨_,h,e⟩ := has_extra hits left (by omega)
    exact False.elim (e h)
  omega

#check choice_or_pin
#print axioms Degree.reliable_count
#print axioms Degree.common_H
#print axioms Degree.choice_or_pin
end WildCycles.Degree
