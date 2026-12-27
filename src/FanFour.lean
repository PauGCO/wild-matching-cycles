import FanFive
set_option autoImplicit false
set_option maxHeartbeats 9600000

namespace WildCycles.Ring.G10
open Fan

private theorem closeFan {k : Nat} {R : Adj} (no : ¬ Has 13 k R) (l : List Nat)
    (w : edges R k (fun i => l[i]?.getD 0) (List.range k))
    (ok : l.length = k ∧ 3 ≤ k ∧ l.Nodup ∧ ∀ u ∈ l, u < 13 := by decide) : False :=
  no (circle l ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 w)

-- If position 8 is the sole missing spoke, the red edge to it forces a second fan.
theorem fanFour (P : Board) (loop : ∀ i, i<10 → P.b i (step 10 i))
    (h0 : P.b 10 0) (h2 : P.b 10 2) (h4 : P.b 10 4) (h6 : P.b 10 6)
    (r8 : P.r 10 8) (r11 : ∀ i, i<10 → i%2=1 → P.r 11 i)
    (r12 : ∀ i, i<10 → i%2=1 → P.r 12 i) : False := by
  have b {u v} (h : P.b u v) := P.bs h
  have r {u v} (h : P.r u v) := P.rs h
  have e (i : Nat) (h : i<10 := by decide) := loop i h
  have x (i : Nat) (h : i<10 := by decide) (o : i%2=1 := by decide) := r11 i h o
  have y (i : Nat) (h : i<10 := by decide) (o : i%2=1 := by decide) := r12 i h o
  have cover (i j : Nat) (hi : i<13 := by decide) (hj : j<13 := by decide)
      (ne : i≠j := by decide) := P.casesAt i j hi hj ne
  have n1_3 : ¬ P.b 1 3 := fun h => closeFan P.nb [1,3,2,10,4,5,6,7,8,9,0] ⟨h,b (e 2),b h2,h4,e 4,e 5,e 6,e 7,e 8,e 9,e 0,trivial⟩
  have n1_10 : ¬ P.b 1 10 := fun h => closeFan P.nb [1,10,2,3,4,5,6,7,8,9,0] ⟨h,h2,e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 0,trivial⟩
  have n3_5 : ¬ P.b 3 5 := fun h => closeFan P.nb [3,5,6,7,8,9,0,1,2,10,4] ⟨h,e 5,e 6,e 7,e 8,e 9,e 0,e 1,b h2,h4,b (e 3),trivial⟩
  have n3_10 : ¬ P.b 3 10 := fun h => closeFan P.nb [3,10,2,1,0,9,8,7,6,5,4] ⟨h,h2,b (e 1),b (e 0),b (e 9),b (e 8),b (e 7),b (e 6),b (e 5),b (e 4),b (e 3),trivial⟩
  have n5_7 : ¬ P.b 5 7 := fun h => closeFan P.nb [5,7,8,9,0,1,2,3,4,10,6] ⟨h,e 7,e 8,e 9,e 0,e 1,e 2,e 3,b h4,h6,b (e 5),trivial⟩
  -- A second red edge at 8 closes a red nine-cycle through the five odd positions.
  have a1 : ¬ P.r 8 1 := fun h => closeFan P.nr [8,1,12,9,11,7,5,3,10] ⟨h,r (y 1),y 9,r (x 9),x 7,r ((cover 5 7).resolve_right n5_7),r ((cover 3 5).resolve_right n3_5),(cover 3 10).resolve_right n3_10,r8,trivial⟩
  have a3 : ¬ P.r 8 3 := fun h => closeFan P.nr [8,3,5,7,11,9,12,1,10] ⟨h,(cover 3 5).resolve_right n3_5,(cover 5 7).resolve_right n5_7,r (x 7),x 9,r (y 9),y 1,(cover 1 10).resolve_right n1_10,r8,trivial⟩
  have a5 : ¬ P.r 8 5 := fun h => closeFan P.nr [8,5,7,11,9,12,1,3,10] ⟨h,(cover 5 7).resolve_right n5_7,r (x 7),x 9,r (y 9),y 1,(cover 1 3).resolve_right n1_3,(cover 3 10).resolve_right n3_10,r8,trivial⟩
  have a7 : ¬ P.r 8 7 := fun h => closeFan P.nr [8,7,12,9,11,5,3,1,10] ⟨h,r (y 7),y 9,r (x 9),x 5,r ((cover 3 5).resolve_right n3_5),r ((cover 1 3).resolve_right n1_3),(cover 1 10).resolve_right n1_10,r8,trivial⟩
  have a9 : ¬ P.r 8 9 := fun h => closeFan P.nr [8,9,12,7,11,5,3,1,10] ⟨h,r (y 9),y 7,r (x 7),x 5,r ((cover 3 5).resolve_right n3_5),r ((cover 1 3).resolve_right n1_3),(cover 1 10).resolve_right n1_10,r8,trivial⟩
  have a11 : ¬ P.r 8 11 := fun h => closeFan P.nr [8,11,9,12,7,5,3,1,10] ⟨h,x 9,r (y 9),y 7,r ((cover 5 7).resolve_right n5_7),r ((cover 3 5).resolve_right n3_5),r ((cover 1 3).resolve_right n1_3),(cover 1 10).resolve_right n1_10,r8,trivial⟩
  have a12 : ¬ P.r 8 12 := fun h => closeFan P.nr [8,12,9,11,7,5,3,1,10] ⟨h,y 9,r (x 9),x 7,r ((cover 5 7).resolve_right n5_7),r ((cover 3 5).resolve_right n3_5),r ((cover 1 3).resolve_right n1_3),(cover 1 10).resolve_right n1_10,r8,trivial⟩
  have w1 := (cover 8 1).resolve_left a1
  have w3 := (cover 8 3).resolve_left a3
  have w5 := (cover 8 5).resolve_left a5
  have w11 := (cover 8 11).resolve_left a11
  have w12 := (cover 8 12).resolve_left a12
  -- Forbid every odd-to-odd chord and odd-to-outsider spoke by blue extension.
  have n1_5 : ¬ P.b 1 5 := fun h => closeFan P.nb [1,5,4,3,2,10,6,7,8,9,0] ⟨h,b (e 4),b (e 3),b (e 2),b h2,h6,e 6,e 7,e 8,e 9,e 0,trivial⟩
  have n1_7 : ¬ P.b 1 7 := fun h => closeFan P.nb [1,7,6,10,2,3,4,5,8,9,0] ⟨h,b (e 6),b h6,h2,e 2,e 3,e 4,b w5,e 8,e 9,e 0,trivial⟩
  have n1_9 : ¬ P.b 1 9 := fun h => closeFan P.nb [1,9,8,7,6,5,4,3,2,10,0] ⟨h,b (e 8),b (e 7),b (e 6),b (e 5),b (e 4),b (e 3),b (e 2),b h2,h0,e 0,trivial⟩
  have n1_11 : ¬ P.b 1 11 := fun h => closeFan P.nb [1,11,8,7,6,5,4,3,2,10,0] ⟨h,b w11,b (e 7),b (e 6),b (e 5),b (e 4),b (e 3),b (e 2),b h2,h0,e 0,trivial⟩
  have n1_12 : ¬ P.b 1 12 := fun h => closeFan P.nb [1,12,8,7,6,5,4,3,2,10,0] ⟨h,b w12,b (e 7),b (e 6),b (e 5),b (e 4),b (e 3),b (e 2),b h2,h0,e 0,trivial⟩
  have n3_7 : ¬ P.b 3 7 := fun h => closeFan P.nb [3,7,6,5,8,9,0,1,2,10,4] ⟨h,b (e 6),b (e 5),b w5,e 8,e 9,e 0,e 1,b h2,h4,b (e 3),trivial⟩
  have n3_9 : ¬ P.b 3 9 := fun h => closeFan P.nb [3,9,0,1,8,7,6,5,4,10,2] ⟨h,e 9,e 0,b w1,b (e 7),b (e 6),b (e 5),b (e 4),b h4,h2,e 2,trivial⟩
  have n3_11 : ¬ P.b 3 11 := fun h => closeFan P.nb [3,11,8,9,0,1,2,10,6,5,4] ⟨h,b w11,e 8,e 9,e 0,e 1,b h2,h6,b (e 5),b (e 4),b (e 3),trivial⟩
  have n3_12 : ¬ P.b 3 12 := fun h => closeFan P.nb [3,12,8,9,0,1,2,10,6,5,4] ⟨h,b w12,e 8,e 9,e 0,e 1,b h2,h6,b (e 5),b (e 4),b (e 3),trivial⟩
  have n5_9 : ¬ P.b 5 9 := fun h => closeFan P.nb [5,9,0,1,8,7,6,10,2,3,4] ⟨h,e 9,e 0,b w1,b (e 7),b (e 6),b h6,h2,e 2,e 3,e 4,trivial⟩
  have n5_10 : ¬ P.b 5 10 := fun h => closeFan P.nb [5,10,4,3,2,1,0,9,8,7,6] ⟨h,h4,b (e 3),b (e 2),b (e 1),b (e 0),b (e 9),b (e 8),b (e 7),b (e 6),b (e 5),trivial⟩
  have n5_11 : ¬ P.b 5 11 := fun h => closeFan P.nb [5,11,8,9,0,1,2,3,4,10,6] ⟨h,b w11,e 8,e 9,e 0,e 1,e 2,e 3,b h4,h6,b (e 5),trivial⟩
  have n5_12 : ¬ P.b 5 12 := fun h => closeFan P.nb [5,12,8,9,0,1,2,3,4,10,6] ⟨h,b w12,e 8,e 9,e 0,e 1,e 2,e 3,b h4,h6,b (e 5),trivial⟩
  have n7_9 : ¬ P.b 7 9 := fun h => closeFan P.nb [7,9,0,1,8,3,2,10,4,5,6] ⟨h,e 9,e 0,b w1,w3,b (e 2),b h2,h4,e 4,e 5,e 6,trivial⟩
  have n7_10 : ¬ P.b 7 10 := fun h => closeFan P.nb [7,10,2,1,0,9,8,3,4,5,6] ⟨h,h2,b (e 1),b (e 0),b (e 9),b (e 8),w3,e 3,e 4,e 5,e 6,trivial⟩
  have n7_11 : ¬ P.b 7 11 := fun h => closeFan P.nb [7,11,8,1,0,10,2,3,4,5,6] ⟨h,b w11,w1,b (e 0),b h0,h2,e 2,e 3,e 4,e 5,e 6,trivial⟩
  have n7_12 : ¬ P.b 7 12 := fun h => closeFan P.nb [7,12,8,1,0,10,2,3,4,5,6] ⟨h,b w12,w1,b (e 0),b h0,h2,e 2,e 3,e 4,e 5,e 6,trivial⟩
  have n9_10 : ¬ P.b 9 10 := fun h => closeFan P.nb [9,10,2,3,4,5,6,7,8,1,0] ⟨h,h2,e 2,e 3,e 4,e 5,e 6,e 7,w1,b (e 0),b (e 9),trivial⟩
  have n9_11 : ¬ P.b 9 11 := fun h => closeFan P.nb [9,11,8,7,6,5,4,10,2,1,0] ⟨h,b w11,b (e 7),b (e 6),b (e 5),b (e 4),b h4,h2,b (e 1),b (e 0),b (e 9),trivial⟩
  have n9_12 : ¬ P.b 9 12 := fun h => closeFan P.nb [9,12,8,7,6,5,4,10,2,1,0] ⟨h,b w12,b (e 7),b (e 6),b (e 5),b (e 4),b h4,h2,b (e 1),b (e 0),b (e 9),trivial⟩
  -- Each odd mate must therefore be in {0,2,4,6}.
  apply limited P 0 2 4 6
  intro i j hi w
  obtain ⟨hj,ne,er,eb⟩ := w
  have be := P.bs eb
  have re := P.rs er
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) with rfl|rfl|rfl|rfl|rfl <;>
    rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨
      j=9 ∨ j=10 ∨ j=11 ∨ j=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | decide | contradiction

end WildCycles.Ring.G10
