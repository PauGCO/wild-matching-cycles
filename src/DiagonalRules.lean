import WMSmall
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Diagonal
variable (G : Game 12)
theorem r0_1 : G.red 0 1 := (G.pair (a:=0) (b:=1) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b0_1 : G.blue 0 1 := (G.pair (a:=0) (b:=1) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r1_0 : G.red 1 0 := (G.pair (a:=1) (b:=0) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b1_0 : G.blue 1 0 := (G.pair (a:=1) (b:=0) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r2_0 : G.red 0 2 → G.red 2 0 := G.rsymm _ _
theorem b2_0 : G.blue 0 2 → G.blue 2 0 := G.bsymm _ _
theorem r2_1 : G.red 1 2 → G.red 2 1 := G.rsymm _ _
theorem b2_1 : G.blue 1 2 → G.blue 2 1 := G.bsymm _ _
theorem r2_3 : G.red 2 3 := (G.pair (a:=2) (b:=3) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b2_3 : G.blue 2 3 := (G.pair (a:=2) (b:=3) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r3_0 : G.red 0 3 → G.red 3 0 := G.rsymm _ _
theorem b3_0 : G.blue 0 3 → G.blue 3 0 := G.bsymm _ _
theorem r3_1 : G.red 1 3 → G.red 3 1 := G.rsymm _ _
theorem b3_1 : G.blue 1 3 → G.blue 3 1 := G.bsymm _ _
theorem r3_2 : G.red 3 2 := (G.pair (a:=3) (b:=2) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b3_2 : G.blue 3 2 := (G.pair (a:=3) (b:=2) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r4_0 : G.red 0 4 → G.red 4 0 := G.rsymm _ _
theorem b4_0 : G.blue 0 4 → G.blue 4 0 := G.bsymm _ _
theorem r4_1 : G.red 1 4 → G.red 4 1 := G.rsymm _ _
theorem b4_1 : G.blue 1 4 → G.blue 4 1 := G.bsymm _ _
theorem r4_2 : G.red 2 4 → G.red 4 2 := G.rsymm _ _
theorem b4_2 : G.blue 2 4 → G.blue 4 2 := G.bsymm _ _
theorem r4_3 : G.red 3 4 → G.red 4 3 := G.rsymm _ _
theorem b4_3 : G.blue 3 4 → G.blue 4 3 := G.bsymm _ _
theorem r4_5 : G.red 4 5 := (G.pair (a:=4) (b:=5) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b4_5 : G.blue 4 5 := (G.pair (a:=4) (b:=5) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r5_0 : G.red 0 5 → G.red 5 0 := G.rsymm _ _
theorem b5_0 : G.blue 0 5 → G.blue 5 0 := G.bsymm _ _
theorem r5_1 : G.red 1 5 → G.red 5 1 := G.rsymm _ _
theorem b5_1 : G.blue 1 5 → G.blue 5 1 := G.bsymm _ _
theorem r5_2 : G.red 2 5 → G.red 5 2 := G.rsymm _ _
theorem b5_2 : G.blue 2 5 → G.blue 5 2 := G.bsymm _ _
theorem r5_3 : G.red 3 5 → G.red 5 3 := G.rsymm _ _
theorem b5_3 : G.blue 3 5 → G.blue 5 3 := G.bsymm _ _
theorem r5_4 : G.red 5 4 := (G.pair (a:=5) (b:=4) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b5_4 : G.blue 5 4 := (G.pair (a:=5) (b:=4) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r6_0 : G.red 0 6 → G.red 6 0 := G.rsymm _ _
theorem b6_0 : G.blue 0 6 → G.blue 6 0 := G.bsymm _ _
theorem r6_1 : G.red 1 6 → G.red 6 1 := G.rsymm _ _
theorem b6_1 : G.blue 1 6 → G.blue 6 1 := G.bsymm _ _
theorem r6_2 : G.red 2 6 → G.red 6 2 := G.rsymm _ _
theorem b6_2 : G.blue 2 6 → G.blue 6 2 := G.bsymm _ _
theorem r6_3 : G.red 3 6 → G.red 6 3 := G.rsymm _ _
theorem b6_3 : G.blue 3 6 → G.blue 6 3 := G.bsymm _ _
theorem r6_4 : G.red 4 6 → G.red 6 4 := G.rsymm _ _
theorem b6_4 : G.blue 4 6 → G.blue 6 4 := G.bsymm _ _
theorem r6_5 : G.red 5 6 → G.red 6 5 := G.rsymm _ _
theorem b6_5 : G.blue 5 6 → G.blue 6 5 := G.bsymm _ _
theorem r6_7 : G.red 6 7 := (G.pair (a:=6) (b:=7) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b6_7 : G.blue 6 7 := (G.pair (a:=6) (b:=7) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r7_0 : G.red 0 7 → G.red 7 0 := G.rsymm _ _
theorem b7_0 : G.blue 0 7 → G.blue 7 0 := G.bsymm _ _
theorem r7_1 : G.red 1 7 → G.red 7 1 := G.rsymm _ _
theorem b7_1 : G.blue 1 7 → G.blue 7 1 := G.bsymm _ _
theorem r7_2 : G.red 2 7 → G.red 7 2 := G.rsymm _ _
theorem b7_2 : G.blue 2 7 → G.blue 7 2 := G.bsymm _ _
theorem r7_3 : G.red 3 7 → G.red 7 3 := G.rsymm _ _
theorem b7_3 : G.blue 3 7 → G.blue 7 3 := G.bsymm _ _
theorem r7_4 : G.red 4 7 → G.red 7 4 := G.rsymm _ _
theorem b7_4 : G.blue 4 7 → G.blue 7 4 := G.bsymm _ _
theorem r7_5 : G.red 5 7 → G.red 7 5 := G.rsymm _ _
theorem b7_5 : G.blue 5 7 → G.blue 7 5 := G.bsymm _ _
theorem r7_6 : G.red 7 6 := (G.pair (a:=7) (b:=6) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b7_6 : G.blue 7 6 := (G.pair (a:=7) (b:=6) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r8_0 : G.red 0 8 → G.red 8 0 := G.rsymm _ _
theorem b8_0 : G.blue 0 8 → G.blue 8 0 := G.bsymm _ _
theorem r8_1 : G.red 1 8 → G.red 8 1 := G.rsymm _ _
theorem b8_1 : G.blue 1 8 → G.blue 8 1 := G.bsymm _ _
theorem r8_2 : G.red 2 8 → G.red 8 2 := G.rsymm _ _
theorem b8_2 : G.blue 2 8 → G.blue 8 2 := G.bsymm _ _
theorem r8_3 : G.red 3 8 → G.red 8 3 := G.rsymm _ _
theorem b8_3 : G.blue 3 8 → G.blue 8 3 := G.bsymm _ _
theorem r8_4 : G.red 4 8 → G.red 8 4 := G.rsymm _ _
theorem b8_4 : G.blue 4 8 → G.blue 8 4 := G.bsymm _ _
theorem r8_5 : G.red 5 8 → G.red 8 5 := G.rsymm _ _
theorem b8_5 : G.blue 5 8 → G.blue 8 5 := G.bsymm _ _
theorem r8_6 : G.red 6 8 → G.red 8 6 := G.rsymm _ _
theorem b8_6 : G.blue 6 8 → G.blue 8 6 := G.bsymm _ _
theorem r8_7 : G.red 7 8 → G.red 8 7 := G.rsymm _ _
theorem b8_7 : G.blue 7 8 → G.blue 8 7 := G.bsymm _ _
theorem r8_9 : G.red 8 9 := (G.pair (a:=8) (b:=9) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b8_9 : G.blue 8 9 := (G.pair (a:=8) (b:=9) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r9_0 : G.red 0 9 → G.red 9 0 := G.rsymm _ _
theorem b9_0 : G.blue 0 9 → G.blue 9 0 := G.bsymm _ _
theorem r9_1 : G.red 1 9 → G.red 9 1 := G.rsymm _ _
theorem b9_1 : G.blue 1 9 → G.blue 9 1 := G.bsymm _ _
theorem r9_2 : G.red 2 9 → G.red 9 2 := G.rsymm _ _
theorem b9_2 : G.blue 2 9 → G.blue 9 2 := G.bsymm _ _
theorem r9_3 : G.red 3 9 → G.red 9 3 := G.rsymm _ _
theorem b9_3 : G.blue 3 9 → G.blue 9 3 := G.bsymm _ _
theorem r9_4 : G.red 4 9 → G.red 9 4 := G.rsymm _ _
theorem b9_4 : G.blue 4 9 → G.blue 9 4 := G.bsymm _ _
theorem r9_5 : G.red 5 9 → G.red 9 5 := G.rsymm _ _
theorem b9_5 : G.blue 5 9 → G.blue 9 5 := G.bsymm _ _
theorem r9_6 : G.red 6 9 → G.red 9 6 := G.rsymm _ _
theorem b9_6 : G.blue 6 9 → G.blue 9 6 := G.bsymm _ _
theorem r9_7 : G.red 7 9 → G.red 9 7 := G.rsymm _ _
theorem b9_7 : G.blue 7 9 → G.blue 9 7 := G.bsymm _ _
theorem r9_8 : G.red 9 8 := (G.pair (a:=9) (b:=8) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b9_8 : G.blue 9 8 := (G.pair (a:=9) (b:=8) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r10_0 : G.red 0 10 → G.red 10 0 := G.rsymm _ _
theorem b10_0 : G.blue 0 10 → G.blue 10 0 := G.bsymm _ _
theorem r10_1 : G.red 1 10 → G.red 10 1 := G.rsymm _ _
theorem b10_1 : G.blue 1 10 → G.blue 10 1 := G.bsymm _ _
theorem r10_2 : G.red 2 10 → G.red 10 2 := G.rsymm _ _
theorem b10_2 : G.blue 2 10 → G.blue 10 2 := G.bsymm _ _
theorem r10_3 : G.red 3 10 → G.red 10 3 := G.rsymm _ _
theorem b10_3 : G.blue 3 10 → G.blue 10 3 := G.bsymm _ _
theorem r10_4 : G.red 4 10 → G.red 10 4 := G.rsymm _ _
theorem b10_4 : G.blue 4 10 → G.blue 10 4 := G.bsymm _ _
theorem r10_5 : G.red 5 10 → G.red 10 5 := G.rsymm _ _
theorem b10_5 : G.blue 5 10 → G.blue 10 5 := G.bsymm _ _
theorem r10_6 : G.red 6 10 → G.red 10 6 := G.rsymm _ _
theorem b10_6 : G.blue 6 10 → G.blue 10 6 := G.bsymm _ _
theorem r10_7 : G.red 7 10 → G.red 10 7 := G.rsymm _ _
theorem b10_7 : G.blue 7 10 → G.blue 10 7 := G.bsymm _ _
theorem r10_8 : G.red 8 10 → G.red 10 8 := G.rsymm _ _
theorem b10_8 : G.blue 8 10 → G.blue 10 8 := G.bsymm _ _
theorem r10_9 : G.red 9 10 → G.red 10 9 := G.rsymm _ _
theorem b10_9 : G.blue 9 10 → G.blue 10 9 := G.bsymm _ _
theorem r10_11 : G.red 10 11 := (G.pair (a:=10) (b:=11) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b10_11 : G.blue 10 11 := (G.pair (a:=10) (b:=11) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem r11_0 : G.red 0 11 → G.red 11 0 := G.rsymm _ _
theorem b11_0 : G.blue 0 11 → G.blue 11 0 := G.bsymm _ _
theorem r11_1 : G.red 1 11 → G.red 11 1 := G.rsymm _ _
theorem b11_1 : G.blue 1 11 → G.blue 11 1 := G.bsymm _ _
theorem r11_2 : G.red 2 11 → G.red 11 2 := G.rsymm _ _
theorem b11_2 : G.blue 2 11 → G.blue 11 2 := G.bsymm _ _
theorem r11_3 : G.red 3 11 → G.red 11 3 := G.rsymm _ _
theorem b11_3 : G.blue 3 11 → G.blue 11 3 := G.bsymm _ _
theorem r11_4 : G.red 4 11 → G.red 11 4 := G.rsymm _ _
theorem b11_4 : G.blue 4 11 → G.blue 11 4 := G.bsymm _ _
theorem r11_5 : G.red 5 11 → G.red 11 5 := G.rsymm _ _
theorem b11_5 : G.blue 5 11 → G.blue 11 5 := G.bsymm _ _
theorem r11_6 : G.red 6 11 → G.red 11 6 := G.rsymm _ _
theorem b11_6 : G.blue 6 11 → G.blue 11 6 := G.bsymm _ _
theorem r11_7 : G.red 7 11 → G.red 11 7 := G.rsymm _ _
theorem b11_7 : G.blue 7 11 → G.blue 11 7 := G.bsymm _ _
theorem r11_8 : G.red 8 11 → G.red 11 8 := G.rsymm _ _
theorem b11_8 : G.blue 8 11 → G.blue 11 8 := G.bsymm _ _
theorem r11_9 : G.red 9 11 → G.red 11 9 := G.rsymm _ _
theorem b11_9 : G.blue 9 11 → G.blue 11 9 := G.bsymm _ _
theorem r11_10 : G.red 11 10 := (G.pair (a:=11) (b:=10) (by decide) (by decide) ⟨rfl,by decide⟩).1
theorem b11_10 : G.blue 11 10 := (G.pair (a:=11) (b:=10) (by decide) (by decide) ⟨rfl,by decide⟩).2
theorem e0 : G.red 0 2 ∨ G.blue 0 2 := G.cover 0 2 (by decide) (by decide) (by decide)
theorem e1 : G.red 0 3 ∨ G.blue 0 3 := G.cover 0 3 (by decide) (by decide) (by decide)
theorem e2 : G.red 0 4 ∨ G.blue 0 4 := G.cover 0 4 (by decide) (by decide) (by decide)
theorem e3 : G.red 0 5 ∨ G.blue 0 5 := G.cover 0 5 (by decide) (by decide) (by decide)
theorem e4 : G.red 0 6 ∨ G.blue 0 6 := G.cover 0 6 (by decide) (by decide) (by decide)
theorem e5 : G.red 0 7 ∨ G.blue 0 7 := G.cover 0 7 (by decide) (by decide) (by decide)
theorem e6 : G.red 0 8 ∨ G.blue 0 8 := G.cover 0 8 (by decide) (by decide) (by decide)
theorem e7 : G.red 0 9 ∨ G.blue 0 9 := G.cover 0 9 (by decide) (by decide) (by decide)
theorem e8 : G.red 0 10 ∨ G.blue 0 10 := G.cover 0 10 (by decide) (by decide) (by decide)
theorem e9 : G.red 0 11 ∨ G.blue 0 11 := G.cover 0 11 (by decide) (by decide) (by decide)
theorem e10 : G.red 1 2 ∨ G.blue 1 2 := G.cover 1 2 (by decide) (by decide) (by decide)
theorem e11 : G.red 1 3 ∨ G.blue 1 3 := G.cover 1 3 (by decide) (by decide) (by decide)
theorem e12 : G.red 1 4 ∨ G.blue 1 4 := G.cover 1 4 (by decide) (by decide) (by decide)
theorem e13 : G.red 1 5 ∨ G.blue 1 5 := G.cover 1 5 (by decide) (by decide) (by decide)
theorem e14 : G.red 1 6 ∨ G.blue 1 6 := G.cover 1 6 (by decide) (by decide) (by decide)
theorem e15 : G.red 1 7 ∨ G.blue 1 7 := G.cover 1 7 (by decide) (by decide) (by decide)
theorem e16 : G.red 1 8 ∨ G.blue 1 8 := G.cover 1 8 (by decide) (by decide) (by decide)
theorem e17 : G.red 1 9 ∨ G.blue 1 9 := G.cover 1 9 (by decide) (by decide) (by decide)
theorem e18 : G.red 1 10 ∨ G.blue 1 10 := G.cover 1 10 (by decide) (by decide) (by decide)
theorem e19 : G.red 1 11 ∨ G.blue 1 11 := G.cover 1 11 (by decide) (by decide) (by decide)
theorem e20 : G.red 2 4 ∨ G.blue 2 4 := G.cover 2 4 (by decide) (by decide) (by decide)
theorem e21 : G.red 2 5 ∨ G.blue 2 5 := G.cover 2 5 (by decide) (by decide) (by decide)
theorem e22 : G.red 2 6 ∨ G.blue 2 6 := G.cover 2 6 (by decide) (by decide) (by decide)
theorem e23 : G.red 2 7 ∨ G.blue 2 7 := G.cover 2 7 (by decide) (by decide) (by decide)
theorem e24 : G.red 2 8 ∨ G.blue 2 8 := G.cover 2 8 (by decide) (by decide) (by decide)
theorem e25 : G.red 2 9 ∨ G.blue 2 9 := G.cover 2 9 (by decide) (by decide) (by decide)
theorem e26 : G.red 2 10 ∨ G.blue 2 10 := G.cover 2 10 (by decide) (by decide) (by decide)
theorem e27 : G.red 2 11 ∨ G.blue 2 11 := G.cover 2 11 (by decide) (by decide) (by decide)
theorem e28 : G.red 3 4 ∨ G.blue 3 4 := G.cover 3 4 (by decide) (by decide) (by decide)
theorem e29 : G.red 3 5 ∨ G.blue 3 5 := G.cover 3 5 (by decide) (by decide) (by decide)
theorem e30 : G.red 3 6 ∨ G.blue 3 6 := G.cover 3 6 (by decide) (by decide) (by decide)
theorem e31 : G.red 3 7 ∨ G.blue 3 7 := G.cover 3 7 (by decide) (by decide) (by decide)
theorem e32 : G.red 3 8 ∨ G.blue 3 8 := G.cover 3 8 (by decide) (by decide) (by decide)
theorem e33 : G.red 3 9 ∨ G.blue 3 9 := G.cover 3 9 (by decide) (by decide) (by decide)
theorem e34 : G.red 3 10 ∨ G.blue 3 10 := G.cover 3 10 (by decide) (by decide) (by decide)
theorem e35 : G.red 3 11 ∨ G.blue 3 11 := G.cover 3 11 (by decide) (by decide) (by decide)
theorem e36 : G.red 4 6 ∨ G.blue 4 6 := G.cover 4 6 (by decide) (by decide) (by decide)
theorem e37 : G.red 4 7 ∨ G.blue 4 7 := G.cover 4 7 (by decide) (by decide) (by decide)
theorem e38 : G.red 4 8 ∨ G.blue 4 8 := G.cover 4 8 (by decide) (by decide) (by decide)
theorem e39 : G.red 4 9 ∨ G.blue 4 9 := G.cover 4 9 (by decide) (by decide) (by decide)
theorem e40 : G.red 4 10 ∨ G.blue 4 10 := G.cover 4 10 (by decide) (by decide) (by decide)
theorem e41 : G.red 4 11 ∨ G.blue 4 11 := G.cover 4 11 (by decide) (by decide) (by decide)
theorem e42 : G.red 5 6 ∨ G.blue 5 6 := G.cover 5 6 (by decide) (by decide) (by decide)
theorem e43 : G.red 5 7 ∨ G.blue 5 7 := G.cover 5 7 (by decide) (by decide) (by decide)
theorem e44 : G.red 5 8 ∨ G.blue 5 8 := G.cover 5 8 (by decide) (by decide) (by decide)
theorem e45 : G.red 5 9 ∨ G.blue 5 9 := G.cover 5 9 (by decide) (by decide) (by decide)
theorem e46 : G.red 5 10 ∨ G.blue 5 10 := G.cover 5 10 (by decide) (by decide) (by decide)
theorem e47 : G.red 5 11 ∨ G.blue 5 11 := G.cover 5 11 (by decide) (by decide) (by decide)
theorem e48 : G.red 6 8 ∨ G.blue 6 8 := G.cover 6 8 (by decide) (by decide) (by decide)
theorem e49 : G.red 6 9 ∨ G.blue 6 9 := G.cover 6 9 (by decide) (by decide) (by decide)
theorem e50 : G.red 6 10 ∨ G.blue 6 10 := G.cover 6 10 (by decide) (by decide) (by decide)
theorem e51 : G.red 6 11 ∨ G.blue 6 11 := G.cover 6 11 (by decide) (by decide) (by decide)
theorem e52 : G.red 7 8 ∨ G.blue 7 8 := G.cover 7 8 (by decide) (by decide) (by decide)
theorem e53 : G.red 7 9 ∨ G.blue 7 9 := G.cover 7 9 (by decide) (by decide) (by decide)
theorem e54 : G.red 7 10 ∨ G.blue 7 10 := G.cover 7 10 (by decide) (by decide) (by decide)
theorem e55 : G.red 7 11 ∨ G.blue 7 11 := G.cover 7 11 (by decide) (by decide) (by decide)
theorem e56 : G.red 8 10 ∨ G.blue 8 10 := G.cover 8 10 (by decide) (by decide) (by decide)
theorem e57 : G.red 8 11 ∨ G.blue 8 11 := G.cover 8 11 (by decide) (by decide) (by decide)
theorem e58 : G.red 9 10 ∨ G.blue 9 10 := G.cover 9 10 (by decide) (by decide) (by decide)
theorem e59 : G.red 9 11 ∨ G.blue 9 11 := G.cover 9 11 (by decide) (by decide) (by decide)
end WildCycles.Diagonal
