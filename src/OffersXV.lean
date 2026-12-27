import SingleXV
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace WildCycles.Finish
open Split Degree
variable {n m k i j x y a b z t D B d g q u : Nat} {G : Game n} {C : Tour n m G.blue}
variable {P F : Nat → Prop}

def Offer (G : Game n) (C : Tour n m G.blue) (x y i : Nat) :=
  G.red x (C.v i) ∨ G.red y (C.v i)

theorem miss_offer (hx : C.Out x) (hy : C.Out y) (hi : i<m) (no : ¬ Offer G C x y i) :
    G.blue x (C.v i) ∧ G.blue y (C.v i) := by
  exact ⟨(G.cover _ _ hx.1 (C.bound _ hi) (hx.2 _ hi)).resolve_left (fun h => no (.inl h)),
         (G.cover _ _ hy.1 (C.bound _ hi) (hy.2 _ hi)).resolve_left (fun h => no (.inr h))⟩

theorem offer_two (no : ¬Has n (m+1) G.blue) (hx : C.Out x) (hy : C.Out y)
    (w : Wild x y) (hi : i<m) (near : j=step m i ∨ j=step m (step m i)) :
    Offer G C x y i ∨ Offer G C x y j := by
  by_cases hit : Offer G C x y i
  · exact .inl hit
  have p := miss_offer hx hy hi hit
  exact .inr (.inl (both_next no hx hy w hi p.1 p.2 near).1)

/-- The last join when two paths of reserved pairs remain. An internal join
is guaranteed on the requested side if there is no cross-join. -/
theorem two_offers (no : ¬Has n (m+1) G.blue) (hx : C.Out x) (hy : C.Out y)
    (ha : C.Out a) (hb : C.Out b) (w : Wild x y) (v : Wild a b)
    (many : Picks k P) (bd : ∀u,P u → u<m) (dense : m<3*k) :
    (∃i,P i ∧ Offer G C x y i ∧ Offer G C a b i) ∨
    (∃i,P i ∧ G.red a (C.v i) ∧ G.red b (C.v i)) := by
  obtain ⟨i,hi,h⟩ := close_positions many bd dense
  have near : ∃j,P j ∧ (j=step m i ∨ j=step m (step m i)) := by
    rcases h with p|p
    · exact ⟨_,p,.inl rfl⟩
    exact ⟨_,p,.inr rfl⟩
  obtain ⟨j,hj,H⟩ := near
  rcases offer_two no hx hy w (bd _ hi) H with p|p
  · by_cases hit : Offer G C a b i
    · exact .inl ⟨i,hi,p,hit⟩
    have d0 := miss_offer ha hb (bd _ hi) hit
    exact .inr ⟨j,hj,both_next no ha hb v (bd _ hi) d0.1 d0.2 H⟩
  by_cases hit : Offer G C a b j
  · exact .inl ⟨j,hj,p,hit⟩
  have d0 := miss_offer ha hb (bd _ hj) hit
  exact .inr ⟨i,hi,both_before no ha hb v (bd _ hi) d0.1 d0.2 H⟩

end WildCycles.Finish
