import EvenHighXI
set_option autoImplicit false
set_option maxHeartbeats 9600000
namespace WildCycles.Track
open Split Critical Degree Folds
variable {n m k i j x y z u v s t a b d r p q w L D h l : Nat} {G : Game n}
variable {P Q X A V U W S T : Nat → Prop} {c : Tour n m G.blue} {f g : Nat → Nat}
variable {F : Nat → Prop} {e : Nat → Nat}
variable {B N : Nat} {Y Z : Nat → Prop}

theorem last_offer (C : Board G A P V F L p B h a b)
    (base : Fit G A P V F L 0 a b) (ha : A a) (hb : A b)
    (cap : B≤h+4) (scale : p=h+2) (pos : 1≤h)
    (low : Covered 2 (fun z => V z ∧ F z ∧ ¬G.red y z)) :
    Fit G A P V F L h a b ∨ Opened G A P V F L (h-1) b y := by
  by_cases ok : Fit G A P V F L h a b
  · exact .inl ok
  right
  have work : Fit G A P V F L (h-1) a b := by
    refine grow C ha hb base ?_
    intro z hz
    have mul := Nat.mul_le_mul_left (p-z) (show 2≤h-z by omega)
    omega
  obtain ⟨f,e,g,H,en⟩ := work
  have normal : ∃f e, Frame G A P V F L (h-1) f e g ∧ f 0=a ∧ f (L-1)=b := by
    rcases en with t|t
    · exact ⟨_,_,H,t⟩
    exact ⟨_,_,rev H,by simpa only [Nat.sub_zero] using t.2,by simpa only [Nat.sub_self] using t.1⟩
  obtain ⟨r,s,W,ra,rb⟩ := normal
  have ends : Ends r L a b := .inl ⟨ra,rb⟩
  have bad : ¬Fit G A P V F L (h-1+1) a b := by rwa [show h-1+1=h by omega]
  have cost : Covered (h-1) (Cost A r s (h-1)) := restrict_cov (range _).2 (fun _ z => z.1)
  have ready := offers_ready C W ends ha hb cost
  rw [show h-(h-1)=1 by omega,show p-(h-1)=3 by omega] at ready
  have dis := disjoint_offers C W ends bad
  let T := fun z => ∃i, Ready A r s L (h-1) i ∧ Offer G V r g (h-1) i z
  have three : Picks (3*1) T := distinct_supply ready _ (fun _ t => t.2)
    (fun _ _ h t => dis _ _ h.1 t.1) (fun i h _ t => ⟨i,h.1,t⟩)
  obtain ⟨z,⟨i,hi,t⟩,free⟩ := has_extra three low (by decide)
  have red : G.red y z :=
    Classical.byContradiction (fun u => free ⟨t.1,open_only C W ends bad hi t,u⟩)
  have fit := rotate_first W (by rwa [ra]) hi.1 hi.2.1 t.2.2
  rw [rb] at fit
  exact ⟨r i,z,W.S.row.mem _ (by have := hi.1;omega),t.1,red,t.2.1,fit⟩
#print axioms Track.last_offer
end WildCycles.Track
