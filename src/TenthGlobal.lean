import Tenth
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace WildCycles.Degree
open Split Critical
variable {n m k i j x y z u v s t a b d r p q : Nat} {J : Game n} {P Q W : Nat → Prop} {f : Nat → Nat}


theorem paired_start {G : Game (target s t)} (bad : Obstruction s t G) :
    ∃U : Tour (target s t) (t-1) G.blue, PairedRing (G:=G) U := by
  obtain ⟨U⟩ := bad.ring
  let V : Tour (target s t) (t-1) G.blue :=
    ⟨U.v,U.long,fun j hj => Nat.lt_of_lt_of_le (U.bound j hj) (Nat.sub_le _ _),U.simple,U.link⟩
  refine ⟨V,?_⟩
  intro i hi
  change mate (U.v i)<target s t
  have lt := U.bound i hi
  unfold evenPart at lt
  unfold mate;split <;> omega

theorem tenth_global (hs : 14≤s) (ht : s+2≤t) (drop : cost (t-2) s+2≤target s t)
    {G : Game (target s t)} (bad : Obstruction s t G) :
    MinDegree (target s t) (s/10+2) G.red := by
  intro x hx
  by_cases hy : mate x<target s t
  · obtain ⟨U,p,q⟩ := pair_omission bad.blue (by omega) drop hx hy
    exact tenth hs ht bad.nr bad.nb U p q
  rcases pick_or_cover (s/10+1) (Neighbours (target s t) G.red x) with h|f
  · exact h
  have low : Low (target s t) t G.red x := by
    obtain ⟨g,f⟩ := f
    refine ⟨hx,g,?_⟩;intro u p
    obtain ⟨j,hj,e⟩ := f _ p
    exact ⟨j,by omega,e⟩
  obtain ⟨U,paired⟩ := paired_start bad
  obtain ⟨i,hi,e⟩ := compulsory low bad.nb U
  exact False.elim (hy (e ▸ paired i hi))

#check tenth_global
#print axioms Degree.paired_start
#print axioms Degree.tenth_global
end WildCycles.Degree
