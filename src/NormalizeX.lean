import CriticalThreshold
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}

/-- Keep both positions, changing only anchors. R and S represent admissible
anchors for the two fixed positions, A is the clique. When a position has
an anchor as mate this is an admissible red edge. -/
theorem normalize_two {R S A : Nat → Prop} (hu : R u) (hv : S v) (ne : u≠v)
    (diff : x≠y) (h1 : A (mate x) → R (mate x)) (h2 : A (mate y) → S (mate y)) :
    ∃a b,R a ∧ S b ∧ a≠b ∧
        (A (mate x) → mate x=a ∨ mate x=b) ∧ (A (mate y) → mate y=a ∨ mate y=b) := by
  by_cases l : A (mate x)
  · by_cases r : A (mate y)
    · exact ⟨_,_,h1 l,h2 r,fun eq => diff (mate_inj eq),fun _ => .inl rfl,fun _ => .inr rfl⟩
    by_cases clash : mate x=v
    · exact ⟨u,v,hu,hv,ne,fun _ => .inr clash,fun h => False.elim (r h)⟩
    exact ⟨_,v,h1 l,hv,clash,fun _ => .inl rfl,fun h => False.elim (r h)⟩
  by_cases r : A (mate y)
  · by_cases clash : u=mate y
    · exact ⟨u,v,hu,hv,ne,fun h => False.elim (l h),fun _ => .inl clash.symm⟩
    exact ⟨u,_,hu,h2 r,clash,fun h => False.elim (l h),fun _ => .inr rfl⟩
  exact ⟨u,v,hu,hv,ne,fun h => False.elim (l h),fun h => False.elim (r h)⟩

theorem normalize_one {R A : Nat → Prop} (hu : R u) (ne : u≠v)
    (h1 : A (mate x) → R (mate x)) :
    ∃a,R a ∧ a≠v ∧ (A (mate x) → mate x=a ∨ mate x=v) := by
  by_cases l : A (mate x)
  · by_cases clash : mate x=v
    · exact ⟨u,hu,ne,fun _ => .inr clash⟩
    exact ⟨_,h1 l,clash,fun _ => .inl rfl⟩
  exact ⟨u,hu,ne,fun h => False.elim (l h)⟩

/-- Bookkeeping for C8. The initial pool has w+M positions. The alpha
indirect attachments use h of their positions in J. At most delta direct
assignments block a mate. j-a joins draw from the remaining pool. -/
theorem normal_pool {alpha h delta j M w blocked pool : Nat}
    (used : h≤alpha) (norm : blocked+h≤alpha+delta)
    (joins : a≤j) (account : pool+(alpha-h)+(j-a)≤w+M+blocked)
    (left : v+alpha+j=w) : pool≤v+(M+alpha+delta)+a := by
  omega

#print axioms Degree.normalize_two
#print axioms Degree.normalize_one
#print axioms Degree.normal_pool
end WildCycles.Degree
