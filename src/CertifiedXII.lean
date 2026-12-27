import FourteenAll
import TenTestXI
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace WildCycles.Table
open Split Ring Fourteen
variable {n i j x y : Nat} {G : Game n}

theorem initial14 {m u1 u2 u3 u4 : Nat}
    (mm : m=13) (c : Tour n m G.blue) (top : ∀u,c.Out u → Covered 5 (Mask G c u))
    (H : PairedRing (G:=G) c) (sz : n=m+5) (hx : c.Out x) (nr : ¬Has n 14 G.red)
    (nb : ¬Has n (m+1) G.blue) (hi : i<m)
    (e : G.blue x (c.v i))
    (e1 : G.blue x (c.v (rotateAt m i u1)))
    (e2 : G.blue x (c.v (rotateAt m i u2)))
    (e3 : G.blue x (c.v (rotateAt m i u3)))
    (e4 : G.blue x (c.v (rotateAt m i u4)))
    (l1 : u1<13) (l2 : u2<13) (l3 : u3<13) (l4 : u4<13)
    (test : QuintX u1 u2 u3 u4) : False := by
  let C := c.shift hi
  have HH : PairedRing (G:=G) C := fun j hj => H _ (rot_lt hi hj)
  have out : C.Out x := ⟨hx.1,fun j hj => hx.2 _ (rot_lt hi hj)⟩
  have root : G.blue x (C.v 0) := by
    change G.blue x (c.v (rotateAt m i 0))
    rwa [show rotateAt m i 0=i by simp [rotateAt,hi]]
  subst m;subst n
  obtain ⟨P,h,f⟩ := assign C HH out nr nb (by decide) (shift_cap c hi top)
  exact test P h (f _ (by decide) root) (f _ l1 e1) (f _ l2 e2) (f _ l3 e3) (f _ l4 e4)

theorem certify14 {m : Nat} (mm : m=13) (c : Tour n m G.blue)
    (top : ∀u,c.Out u → Covered 5 (Mask G c u)) (H : PairedRing (G:=G) c)
    (sz : n=m+5) (hx : c.Out x) (nr : ¬Has n 14 G.red) (nb : ¬Has n (m+1) G.blue)
    (p : Picks 5 (Mask G c x)) : False := by
  obtain ⟨f,row,mono⟩ := ordered_row id p
  have stop : Stuck G c := fun ⟨r,_⟩ => nb ⟨r⟩
  have sep : ∀ i j,i<j → j<5 → f i+2≤f j := by
    intro i j ij hi
    have le : f i≤f j := mono _ _ ij hi
    have ne : f i≠f j := fun e => (Nat.ne_of_lt ij) (row.inj _ _ (by omega) hi e)
    have lt := (row.mem j hi).1
    by_cases h : f i+1=f j
    · exfalso;apply no_next c stop hx (row.mem i (by omega))
      rw [show step m (f i)=f j by unfold step;split <;> omega]
      exact (row.mem j hi).2
    omega
  have h0 := row.mem 0 (by decide)
  have t0 := h0.1
  have h1 := row.mem 1 (by decide)
  have t1 := h1.1
  have d1 := sep 0 1 (by decide) (by decide)
  have h2 := row.mem 2 (by decide)
  have t2 := h2.1
  have d2 := sep 1 2 (by decide) (by decide)
  have h3 := row.mem 3 (by decide)
  have t3 := h3.1
  have d3 := sep 2 3 (by decide) (by decide)
  have h4 := row.mem 4 (by decide)
  have t4 := h4.1
  have d4 := sep 3 4 (by decide) (by decide)
  have wrap : f 4+2≤m+f 0 := by
    by_cases h : f 4+1=m ∧ f 0=0
    · exfalso;apply no_next c stop hx h4
      rw [show step m (f 4)=f 0 by unfold step;split <;> omega]
      exact h0.2
    omega
  have sub1 : f 1=f 0+2 ∨ f 1=f 0+3 ∨ f 1=f 0+4 ∨ f 1=f 0+5 := by omega
  rcases sub1 with w1|w1|w1|w1
  · skip
    have sub2 : f 2=f 0+4 ∨ f 2=f 0+5 ∨ f 2=f 0+6 ∨ f 2=f 0+7 := by omega
    rcases sub2 with w2|w2|w2|w2
    · skip
      have sub3 : f 3=f 0+6 ∨ f 3=f 0+7 ∨ f 3=f 0+8 ∨ f 3=f 0+9 := by omega
      rcases sub3 with w3|w3|w3|w3
      · skip
        have sub4 : f 4=f 0+8 ∨ f 4=f 0+9 ∨ f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4|w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t0 h0.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_8
          · rw [show rotateAt m (f 0) 2=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 0) 4=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 0) 6=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 0) 8=f 4 by unfold rotateAt;split <;> omega];exact h4.2
        · skip
          refine initial14 mm c top H sz hx nr nb t0 h0.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_9
          · rw [show rotateAt m (f 0) 2=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 0) 4=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 0) 6=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 0) 9=f 4 by unfold rotateAt;split <;> omega];exact h4.2
        · skip
          refine initial14 mm c top H sz hx nr nb t0 h0.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_10
          · rw [show rotateAt m (f 0) 2=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 0) 4=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 0) 6=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 0) 10=f 4 by unfold rotateAt;split <;> omega];exact h4.2
        · skip
          refine initial14 mm c top H sz hx nr nb t4 h4.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_8
          · rw [show rotateAt m (f 4) 2=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 4) 4=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 4) 6=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 4) 8=f 3 by unfold rotateAt;split <;> omega];exact h3.2
      · skip
        have sub4 : f 4=f 0+9 ∨ f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t0 h0.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_9
          · rw [show rotateAt m (f 0) 2=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 0) 4=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 0) 7=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 0) 9=f 4 by unfold rotateAt;split <;> omega];exact h4.2
        · skip
          refine initial14 mm c top H sz hx nr nb t0 h0.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_10
          · rw [show rotateAt m (f 0) 2=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 0) 4=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 0) 7=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 0) 10=f 4 by unfold rotateAt;split <;> omega];exact h4.2
        · skip
          refine initial14 mm c top H sz hx nr nb t4 h4.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_9
          · rw [show rotateAt m (f 4) 2=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 4) 4=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 4) 6=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 4) 9=f 3 by unfold rotateAt;split <;> omega];exact h3.2
      · skip
        have sub4 : f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t0 h0.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_8_10
          · rw [show rotateAt m (f 0) 2=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 0) 4=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 0) 8=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 0) 10=f 4 by unfold rotateAt;split <;> omega];exact h4.2
        · skip
          refine initial14 mm c top H sz hx nr nb t4 h4.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_10
          · rw [show rotateAt m (f 4) 2=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 4) 4=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 4) 6=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 4) 10=f 3 by unfold rotateAt;split <;> omega];exact h3.2
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t3 h3.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_8
          · rw [show rotateAt m (f 3) 2=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 3) 4=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 3) 6=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 3) 8=f 2 by unfold rotateAt;split <;> omega];exact h2.2
    · skip
      have sub3 : f 3=f 0+7 ∨ f 3=f 0+8 ∨ f 3=f 0+9 := by omega
      rcases sub3 with w3|w3|w3
      · skip
        have sub4 : f 4=f 0+9 ∨ f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t2 h2.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_8_10
          · rw [show rotateAt m (f 2) 2=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 2) 4=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 2) 8=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 2) 10=f 1 by unfold rotateAt;split <;> omega];exact h1.2
        · skip
          refine initial14 mm c top H sz hx nr nb t0 h0.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_5_7_10
          · rw [show rotateAt m (f 0) 2=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 0) 5=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 0) 7=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 0) 10=f 4 by unfold rotateAt;split <;> omega];exact h4.2
        · skip
          refine initial14 mm c top H sz hx nr nb t4 h4.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_9
          · rw [show rotateAt m (f 4) 2=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 4) 4=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 4) 7=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 4) 9=f 3 by unfold rotateAt;split <;> omega];exact h3.2
      · skip
        have sub4 : f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t3 h3.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_5_7_10
          · rw [show rotateAt m (f 3) 2=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 3) 5=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 3) 7=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 3) 10=f 2 by unfold rotateAt;split <;> omega];exact h2.2
        · skip
          refine initial14 mm c top H sz hx nr nb t4 h4.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_10
          · rw [show rotateAt m (f 4) 2=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 4) 4=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 4) 7=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 4) 10=f 3 by unfold rotateAt;split <;> omega];exact h3.2
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t3 h3.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_9
          · rw [show rotateAt m (f 3) 2=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 3) 4=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 3) 6=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 3) 9=f 2 by unfold rotateAt;split <;> omega];exact h2.2
    · skip
      have sub3 : f 3=f 0+8 ∨ f 3=f 0+9 := by omega
      rcases sub3 with w3|w3
      · skip
        have sub4 : f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t2 h2.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_9
          · rw [show rotateAt m (f 2) 2=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 2) 4=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 2) 7=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 2) 9=f 1 by unfold rotateAt;split <;> omega];exact h1.2
        · skip
          refine initial14 mm c top H sz hx nr nb t4 h4.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_8_10
          · rw [show rotateAt m (f 4) 2=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 4) 4=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 4) 8=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 4) 10=f 3 by unfold rotateAt;split <;> omega];exact h3.2
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t3 h3.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_10
          · rw [show rotateAt m (f 3) 2=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 3) 4=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 3) 6=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 3) 10=f 2 by unfold rotateAt;split <;> omega];exact h2.2
    · skip
      have sub3 : f 3=f 0+9 := by omega
      rcases sub3 with w3
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t2 h2.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_8
          · rw [show rotateAt m (f 2) 2=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 2) 4=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 2) 6=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 2) 8=f 1 by unfold rotateAt;split <;> omega];exact h1.2
  · skip
    have sub2 : f 2=f 0+5 ∨ f 2=f 0+6 ∨ f 2=f 0+7 := by omega
    rcases sub2 with w2|w2|w2
    · skip
      have sub3 : f 3=f 0+7 ∨ f 3=f 0+8 ∨ f 3=f 0+9 := by omega
      rcases sub3 with w3|w3|w3
      · skip
        have sub4 : f 4=f 0+9 ∨ f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t1 h1.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_10
          · rw [show rotateAt m (f 1) 2=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 1) 4=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 1) 6=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 1) 10=f 0 by unfold rotateAt;split <;> omega];exact h0.2
        · skip
          refine initial14 mm c top H sz hx nr nb t1 h1.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_10
          · rw [show rotateAt m (f 1) 2=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 1) 4=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 1) 7=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 1) 10=f 0 by unfold rotateAt;split <;> omega];exact h0.2
        · skip
          refine initial14 mm c top H sz hx nr nb t1 h1.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_8_10
          · rw [show rotateAt m (f 1) 2=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 1) 4=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 1) 8=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 1) 10=f 0 by unfold rotateAt;split <;> omega];exact h0.2
      · skip
        have sub4 : f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t1 h1.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_5_7_10
          · rw [show rotateAt m (f 1) 2=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 1) 5=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 1) 7=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 1) 10=f 0 by unfold rotateAt;split <;> omega];exact h0.2
        · skip
          refine initial14 mm c top H sz hx nr nb t4 h4.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_5_7_10
          · rw [show rotateAt m (f 4) 2=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 4) 5=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 4) 7=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 4) 10=f 3 by unfold rotateAt;split <;> omega];exact h3.2
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t3 h3.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_9
          · rw [show rotateAt m (f 3) 2=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 3) 4=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 3) 7=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 3) 9=f 2 by unfold rotateAt;split <;> omega];exact h2.2
    · skip
      have sub3 : f 3=f 0+8 ∨ f 3=f 0+9 := by omega
      rcases sub3 with w3|w3
      · skip
        have sub4 : f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t2 h2.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_10
          · rw [show rotateAt m (f 2) 2=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 2) 4=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 2) 7=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 2) 10=f 1 by unfold rotateAt;split <;> omega];exact h1.2
        · skip
          refine initial14 mm c top H sz hx nr nb t2 h2.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_5_7_10
          · rw [show rotateAt m (f 2) 2=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 2) 5=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 2) 7=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 2) 10=f 1 by unfold rotateAt;split <;> omega];exact h1.2
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t3 h3.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_10
          · rw [show rotateAt m (f 3) 2=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 3) 4=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 3) 7=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 3) 10=f 2 by unfold rotateAt;split <;> omega];exact h2.2
    · skip
      have sub3 : f 3=f 0+9 := by omega
      rcases sub3 with w3
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t2 h2.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_9
          · rw [show rotateAt m (f 2) 2=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 2) 4=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 2) 6=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 2) 9=f 1 by unfold rotateAt;split <;> omega];exact h1.2
  · skip
    have sub2 : f 2=f 0+6 ∨ f 2=f 0+7 := by omega
    rcases sub2 with w2|w2
    · skip
      have sub3 : f 3=f 0+8 ∨ f 3=f 0+9 := by omega
      rcases sub3 with w3|w3
      · skip
        have sub4 : f 4=f 0+10 ∨ f 4=f 0+11 := by omega
        rcases sub4 with w4|w4
        · skip
          refine initial14 mm c top H sz hx nr nb t1 h1.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_9
          · rw [show rotateAt m (f 1) 2=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 1) 4=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 1) 6=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 1) 9=f 0 by unfold rotateAt;split <;> omega];exact h0.2
        · skip
          refine initial14 mm c top H sz hx nr nb t1 h1.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_7_9
          · rw [show rotateAt m (f 1) 2=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 1) 4=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 1) 7=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 1) 9=f 0 by unfold rotateAt;split <;> omega];exact h0.2
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t3 h3.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_8_10
          · rw [show rotateAt m (f 3) 2=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 3) 4=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 3) 8=f 1 by unfold rotateAt;split <;> omega];exact h1.2
          · rw [show rotateAt m (f 3) 10=f 2 by unfold rotateAt;split <;> omega];exact h2.2
    · skip
      have sub3 : f 3=f 0+9 := by omega
      rcases sub3 with w3
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t2 h2.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_10
          · rw [show rotateAt m (f 2) 2=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 2) 4=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 2) 6=f 0 by unfold rotateAt;split <;> omega];exact h0.2
          · rw [show rotateAt m (f 2) 10=f 1 by unfold rotateAt;split <;> omega];exact h1.2
  · skip
    have sub2 : f 2=f 0+7 := by omega
    rcases sub2 with w2
    · skip
      have sub3 : f 3=f 0+9 := by omega
      rcases sub3 with w3
      · skip
        have sub4 : f 4=f 0+11 := by omega
        rcases sub4 with w4
        · skip
          refine initial14 mm c top H sz hx nr nb t1 h1.2 ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) Fourteen.contacts2_4_6_8
          · rw [show rotateAt m (f 1) 2=f 2 by unfold rotateAt;split <;> omega];exact h2.2
          · rw [show rotateAt m (f 1) 4=f 3 by unfold rotateAt;split <;> omega];exact h3.2
          · rw [show rotateAt m (f 1) 6=f 4 by unfold rotateAt;split <;> omega];exact h4.2
          · rw [show rotateAt m (f 1) 8=f 0 by unfold rotateAt;split <;> omega];exact h0.2

theorem cert14 : RingTest 14 14 5 := by
  intro G c H no ⟨x,hx,p⟩ top
  apply Classical.byContradiction;intro nr
  exact certify14 (by decide) c top H (by decide) hx nr no p

#check cert14
#print axioms Table.cert14
end WildCycles.Table
