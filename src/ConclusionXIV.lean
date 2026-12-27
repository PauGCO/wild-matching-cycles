import TheWindowXIV
import ExampleXIV
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem wide_gap (o : Outlet G c x)
    (avoid : ∀y,c.Out y → ∀i,Mask G c y i →
        ¬After G c x (c.v i) ∧ ¬Mask G c x (step m i)) :
    ∃a,a<m ∧ ¬Mask G c x a ∧ ¬Mask G c x (step m a) ∧
      ¬Mask G c x (step m (step m a)) ∧ ∃y,c.Out y ∧
        G.blue y (c.v (step m a)) ∧ ¬G.red y (c.v (step m a)) := by
  obtain ⟨y,i,hy,hi,p,h⟩ := o
  have v := avoid _ hy _ hi
  obtain ⟨a,ha,e⟩ := step_onto hi.1
  refine ⟨a,ha,fun b => v.1 ⟨a,b,congrArg c.v e⟩,?_⟩
  rw [e]
  exact ⟨fun b => p b.2,v.2,y,hy,hi.2,h.resolve_left v.1⟩

theorem results :
    (∀s t, 3≤s → s≤t →
      Exact s t (answer s t) ∨ (15≤s ∧ Five s t ∧ Exact s t (answer s t+1))) ∧
    (∀h, 2≤h → Exact (3*h) (3*h) (4*h)) ∧
    (FullFormula ↔ SpreadWindow) ∧ (Exact 15 16 20 ↔ SixSpread) :=
  ⟨universal_conclusion.1,universal_conclusion.2.1,spread_window,six_spread⟩

#check wide_gap
#check results
#print axioms Track.wide_gap
#print axioms Track.results
end WildCycles.Track
