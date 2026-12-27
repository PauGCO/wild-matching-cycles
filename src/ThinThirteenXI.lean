import PairThirteenXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

def RareTest (t r : Nat) :=
  ∀ (J : Game (target 13 t)) (c : Tour (target 13 t) (t-1) J.blue),
      PairedRing (G:=J) c → ¬Has (target 13 t) t J.blue →
      ∀x,c.Out x → Picks 5 (Mask J c x) →
      (∀y,c.Out y → Covered 5 (Mask J c y)) →
      Covered r (ExceptionalBase J c x) → Has (target 13 t) 13 J.red

theorem rare_of (j : RingTest 13 t 5) : RareTest t r :=
  fun J c H no x hx p top _ => j J c H no ⟨x,hx,p⟩ top

theorem rare_self (small : RareTest 13 2) : RingTest 13 13 5 := by
  intro J c H no ⟨x,hx,p⟩ top
  have cap := (c.outside_cover (k:=5) (by decide)).erase hx
  have stop : Stuck J c := fun ⟨d,_⟩ => no ⟨d⟩
  have t : Covered 4 (ExceptionalBase J c x) := by
    apply restrict_cov cap
    rintro y ⟨oy,i,hi,b⟩
    exact ⟨oy,fun e => no_next c stop hx hi (e ▸ b)⟩
  obtain ⟨q,hq,qc⟩ := measure t
  by_cases sm : q≤2
  · obtain ⟨g,b⟩ := qc.2
    exact small J c H no x hx p top ⟨g,fun _ e => by obtain ⟨i,hi,e⟩ := b _ e;exact ⟨i,by omega,e⟩⟩
  exact near_ring (U:=1) (k:=5) (r:=2) H hx no p top
    (by decide) (by intro;decide) (by decide) (by decide) (by omega) (by decide) (by decide)
    (by decide) qc (by omega) (by omega) (by omega) (by decide) (by decide)

theorem rare_next (small : RareTest 14 1) : RingTest 13 14 5 := by
  intro J c H no ⟨x,hx,p⟩ top
  have cap : Covered 5 (ExceptionalBase J c x) :=
    restrict_cov (c.outside_cover (k:=5) (by decide)) (fun _ z => z.1)
  obtain ⟨q,hq,qc⟩ := measure cap
  by_cases sm : q≤1
  · obtain ⟨g,b⟩ := qc.2
    exact small J c H no x hx p top ⟨g,fun _ e => by obtain ⟨i,hi,e⟩ := b _ e;exact ⟨i,by omega,e⟩⟩
  exact even_many (k:=5) (r:=2) H hx no p top (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qc (by omega)

theorem rare_tests : Tests13 ↔ RareTest 13 2 ∧ RareTest 14 1 := by
  rw [pair_thirteen]
  exact ⟨fun z => ⟨rare_of z.1,rare_of z.2⟩,fun z => ⟨rare_self z.1,rare_next z.2⟩⟩

theorem rare_five (d : DiracStatement) (w : WeakStatement) :
    FullFormula ↔ (RareTest 13 2 ∧ RareTest 14 1) ∧ RestrictedFive := by
  rw [conditional_five d w,rare_tests]

#check rare_tests
#check rare_five
#print axioms Track.rare_self
#print axioms Track.rare_next
#print axioms Track.rare_tests
#print axioms Track.rare_five
end WildCycles.Track
