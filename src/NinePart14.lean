import NineRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Nine
variable (G : Game 11)

theorem b89_137 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (r3_9 : G.red 3 9) (b5_8 : G.blue 5 8) (b2_7 : G.blue 2 7) (r1_9 : G.red 1 9) (b0_4 : G.blue 0 4) (b5_7 : G.blue 5 7) (r3_8 : G.red 3 8) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e43 G with r6_9|b6_9
  · rcases e8 G with r0_10|b0_10
    · rcases e31 G with r3_10|b3_10
      · rcases e23 G with r2_9|b2_9
        · rcases e44 G with r6_10|b6_10
          · exact Or.inl (cyc8 0 1 8 3 2 9 6 10 rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
          · rcases e48 G with r8_10|b8_10
            · rcases e14 G with r1_7|b1_7
              · exact Or.inl (cyc8 0 1 7 6 9 2 3 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
              · rcases e24 G with r2_10|b2_10
                · rcases e27 G with r3_6|b3_6
                  · exact Or.inl (cyc8 0 1 8 3 6 9 2 10 rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_6 r6_9 (r9_2 G r2_9) r2_10 (r10_0 G r0_10))
                  · rcases e35 G with r4_9|b4_9
                    · rcases e34 G with r4_8|b4_8
                      · exact Or.inl (cyc8 0 1 8 4 9 2 3 10 rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                      · exact Or.inr (cyc9 0 1 7 5 8 4 6 3 2 rfl (b0_1 G) b1_7 (b7_5 G b5_7) b5_8 (b8_4 G b4_8) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 2 3 6 7 5 8 9 4 rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                · rcases e42 G with r6_8|b6_8
                  · exact Or.inl (cyc8 0 1 8 6 9 2 3 10 rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · exact Or.inr (cyc9 0 1 7 2 10 6 8 5 4 rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_10 (b10_6 G b6_10) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
            · rcases e14 G with r1_7|b1_7
              · exact Or.inl (cyc8 0 1 7 6 9 2 3 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
              · rcases e20 G with r2_6|b2_6
                · exact Or.inl (cyc8 0 1 8 9 6 2 3 10 rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                · exact Or.inr (cyc9 0 1 7 2 6 10 8 5 4 rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_6 b6_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · rcases e14 G with r1_7|b1_7
          · exact Or.inl (cyc8 0 1 7 6 9 8 3 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
          · exact Or.inr (cyc9 0 1 7 6 4 5 8 9 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
      · rcases e47 G with r7_10|b7_10
        · exact Or.inl (cyc8 0 1 8 3 9 6 7 10 rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
        · rcases e44 G with r6_10|b6_10
          · rcases e41 G with r5_10|b5_10
            · rcases e35 G with r4_9|b4_9
              · exact Or.inl (cyc8 0 1 8 3 9 4 5 10 rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
              · exact Or.inr (cyc9 0 2 3 10 7 5 8 9 4 rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
            · rcases e20 G with r2_6|b2_6
              · exact Or.inl (cyc8 0 1 8 9 3 2 6 10 rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_0 G r0_10))
              · rcases e10 G with r1_3|b1_3
                · rcases e45 G with r7_8|b7_8
                  · exact Or.inl (cyc8 0 1 3 9 8 7 6 10 rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                  · exact Or.inr (cyc9 0 2 3 10 5 8 7 6 4 rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (cyc9 0 1 3 2 6 7 10 5 4 rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · rcases e49 G with r9_10|b9_10
            · rcases e12 G with r1_5|b1_5
              · rcases e34 G with r4_8|b4_8
                · exact Or.inl (cyc8 0 1 5 4 8 3 9 10 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_9 r9_10 (r10_0 G r0_10))
                · exact Or.inr (cyc9 0 2 3 10 6 7 5 8 4 rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) b5_8 (b8_4 G b4_8) (b4_0 G b0_4))
              · exact Or.inr (cyc9 0 1 5 4 6 7 10 3 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (cyc9 0 2 7 5 8 9 10 6 4 rfl b0_2 b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
    · rcases e49 G with r9_10|b9_10
      · rcases e41 G with r5_10|b5_10
        · rcases e44 G with r6_10|b6_10
          · rcases e48 G with r8_10|b8_10
            · rcases e11 G with r1_4|b1_4
              · exact Or.inl (cyc8 1 4 5 10 6 9 3 8 rfl r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_9 (r9_3 G r3_9) r3_8 (r8_1 G r1_8))
              · rcases e23 G with r2_9|b2_9
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (cyc8 0 1 8 3 2 9 10 5 rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_10 (r10_5 G r5_10) (r5_0 G r0_5))
                  · rcases e10 G with r1_3|b1_3
                    · rcases e18 G with r2_4|b2_4
                      · exact Or.inl (cyc8 1 3 2 4 5 10 6 9 rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_9 (r9_1 G r1_9))
                      · rcases e46 G with r7_9|b7_9
                        · exact Or.inl (cyc8 1 3 2 9 7 6 10 8 rfl r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_1 G r1_8))
                        · rcases e13 G with r1_6|b1_6
                          · rcases e25 G with r3_4|b3_4
                            · exact Or.inl (cyc8 1 3 4 5 10 6 9 8 rfl r1_3 r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_1 G r1_8))
                            · exact Or.inr (cyc9 0 1 4 3 2 7 9 8 5 rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                          · exact Or.inr (cyc9 0 1 6 4 2 7 9 8 5 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) b2_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                    · rcases e45 G with r7_8|b7_8
                      · rcases e35 G with r4_9|b4_9
                        · exact Or.inl (cyc8 1 8 7 6 10 5 4 9 rfl r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_1 G r1_9))
                        · exact Or.inr (cyc9 0 1 3 2 7 5 8 9 4 rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                      · exact Or.inr (cyc9 0 2 3 1 4 6 7 8 5 rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 b4_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_0 G b0_5))
                · exact Or.inr (cyc9 0 1 4 6 7 5 8 9 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · rcases e25 G with r3_4|b3_4
              · exact Or.inl (cyc8 1 8 3 4 5 10 6 9 rfl r1_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_9 (r9_1 G r1_9))
              · exact Or.inr (cyc9 0 2 3 4 6 7 5 8 10 rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 b8_10 (b10_0 G b0_10))
          · rcases e11 G with r1_4|b1_4
            · rcases e31 G with r3_10|b3_10
              · rcases e23 G with r2_9|b2_9
                · exact Or.inl (cyc8 1 4 5 10 3 2 9 8 rfl r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                · exact Or.inr (cyc9 0 4 5 8 9 2 7 6 10 rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
              · rcases e45 G with r7_8|b7_8
                · exact Or.inl (cyc8 1 4 5 10 9 6 7 8 rfl r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_1 G r1_8))
                · exact Or.inr (cyc9 0 2 3 10 6 7 8 5 4 rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
            · rcases e48 G with r8_10|b8_10
              · rcases e9 G with r1_2|b1_2
                · rcases e26 G with r3_5|b3_5
                  · rcases e35 G with r4_9|b4_9
                    · exact Or.inl (cyc8 1 2 3 5 4 9 10 8 rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_8 G r8_10) (r8_1 G r1_8))
                    · exact Or.inr (cyc9 0 1 4 9 8 5 7 6 10 rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 1 4 5 3 2 7 6 10 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                · rcases e26 G with r3_5|b3_5
                  · rcases e47 G with r7_10|b7_10
                    · exact Or.inl (cyc8 1 8 3 5 10 7 6 9 rfl r1_8 (r8_3 G r3_8) r3_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
                    · rcases e42 G with r6_8|b6_8
                      · rcases e23 G with r2_9|b2_9
                        · rcases e12 G with r1_5|b1_5
                          · rcases e27 G with r3_6|b3_6
                            · exact Or.inl (cyc8 1 5 10 8 6 3 2 9 rfl r1_5 r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_1 G r1_9))
                            · exact Or.inr (cyc9 0 1 2 3 6 4 5 7 10 rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_0 G b0_10))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (cyc8 0 1 8 6 9 10 5 3 rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_9 r9_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_0 G r0_3))
                            · exact Or.inr (cyc9 0 1 5 4 6 10 7 2 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (cyc9 0 1 2 9 8 5 4 6 10 rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 1 2 7 10 6 8 5 4 rfl (b0_1 G) b1_2 b2_7 b7_10 (b10_6 G b6_10) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (cyc9 0 1 4 5 3 2 7 6 10 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 1 4 5 8 10 6 7 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
        · rcases e31 G with r3_10|b3_10
          · rcases e44 G with r6_10|b6_10
            · rcases e11 G with r1_4|b1_4
              · rcases e23 G with r2_9|b2_9
                · rcases e33 G with r4_7|b4_7
                  · exact Or.inl (cyc8 1 4 7 6 9 2 3 8 rfl r1_4 r4_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_1 G r1_8))
                  · rcases e42 G with r6_8|b6_8
                    · rcases e37 G with r5_6|b5_6
                      · exact Or.inl (cyc8 1 4 5 6 8 3 2 9 rfl r1_4 (r4_5 G) r5_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_1 G r1_9))
                      · rcases e35 G with r4_9|b4_9
                        · exact Or.inl (cyc8 1 4 9 2 3 10 6 8 rfl r1_4 r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_6 G r6_10) r6_8 (r8_1 G r1_8))
                        · exact Or.inr (cyc9 0 2 7 6 4 9 8 5 10 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
                    · rcases e25 G with r3_4|b3_4
                      · rcases e17 G with r1_10|b1_10
                        · rcases e37 G with r5_6|b5_6
                          · exact Or.inl (cyc8 1 4 5 6 9 2 3 8 rfl r1_4 (r4_5 G) r5_6 r6_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_1 G r1_8))
                          · rcases e28 G with r3_7|b3_7
                            · exact Or.inl (cyc8 1 4 3 7 6 10 9 8 rfl r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                            · exact Or.inr (cyc9 0 2 3 7 4 6 8 5 10 rfl b0_2 (b2_3 G) b3_7 (b7_4 G b4_7) b4_6 b6_8 (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
                        · exact Or.inr (cyc9 0 1 10 5 8 6 4 7 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_8 (b8_6 G b6_8) (b6_4 G b4_6) b4_7 (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 2 3 4 7 6 8 5 10 rfl b0_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_8 (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 4 6 7 2 9 8 5 10 rfl b0_4 b4_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
              · rcases e22 G with r2_8|b2_8
                · rcases e46 G with r7_9|b7_9
                  · exact Or.inl (cyc8 1 8 2 3 10 6 7 9 rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_1 G r1_9))
                  · exact Or.inr (cyc9 0 1 4 6 7 9 8 5 10 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 1 4 6 7 2 8 5 10 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
            · rcases e23 G with r2_9|b2_9
              · rcases e10 G with r1_3|b1_3
                · rcases e34 G with r4_8|b4_8
                  · rcases e48 G with r8_10|b8_10
                    · rcases e35 G with r4_9|b4_9
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (cyc8 0 1 3 2 9 8 4 5 rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e46 G with r7_9|b7_9
                          · rcases e37 G with r5_6|b5_6
                            · exact Or.inl (cyc8 1 3 2 9 6 5 4 8 rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_1 G r1_8))
                            · rcases e33 G with r4_7|b4_7
                              · exact Or.inl (cyc8 1 3 2 9 6 7 4 8 rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_1 G r1_8))
                              · rcases e17 G with r1_10|b1_10
                                · rcases e20 G with r2_6|b2_6
                                  · exact Or.inl (cyc8 1 3 2 6 7 9 4 8 rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_8 (r8_1 G r1_8))
                                  · rcases e45 G with r7_8|b7_8
                                    · exact Or.inl (cyc8 1 3 2 9 6 7 8 10 rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_1 G r1_10))
                                    · rcases e27 G with r3_6|b3_6
                                      · exact Or.inl (cyc8 1 3 6 7 9 4 8 10 rfl r1_3 r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_8 r8_10 (r10_1 G r1_10))
                                      · exact Or.inr (cyc9 0 2 3 6 4 7 8 5 10 rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) b4_7 b7_8 (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
                                · rcases e27 G with r3_6|b3_6
                                  · rcases e22 G with r2_8|b2_8
                                    · rcases e25 G with r3_4|b3_4
                                      · rcases e14 G with r1_7|b1_7
                                        · exact Or.inl (cyc8 1 3 2 8 4 9 6 7 rfl r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                        · rcases e26 G with r3_5|b3_5
                                          · exact Or.inl (cyc8 1 8 4 5 3 6 7 9 rfl r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                                          · exact Or.inr (cyc9 0 1 7 2 3 5 4 6 10 rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                                      · exact Or.inr (cyc9 0 1 10 5 6 7 2 3 4 rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))
                                    · exact Or.inr (cyc9 0 1 10 5 8 2 7 6 4 rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_8 (b8_2 G b2_8) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                  · exact Or.inr (cyc9 0 1 10 5 4 7 6 3 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 2 7 9 8 5 4 6 10 rfl b0_2 b2_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 2 7 5 8 9 4 6 10 rfl b0_2 b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_10 (b10_0 G b0_10))
                    · rcases e9 G with r1_2|b1_2
                      · rcases e28 G with r3_7|b3_7
                        · rcases e35 G with r4_9|b4_9
                          · exact Or.inl (cyc8 1 2 3 7 6 9 4 8 rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_8 (r8_1 G r1_8))
                          · exact Or.inr (cyc9 0 2 7 5 8 9 4 6 10 rfl b0_2 b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_10 (b10_0 G b0_10))
                        · exact Or.inr (cyc9 0 2 3 7 5 8 10 6 4 rfl b0_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_8 b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
                      · exact Or.inr (cyc9 0 1 2 7 5 8 10 6 4 rfl (b0_1 G) b1_2 b2_7 (b7_5 G b5_7) b5_8 b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
                  · rcases e20 G with r2_6|b2_6
                    · rcases e14 G with r1_7|b1_7
                      · exact Or.inl (cyc8 1 7 6 2 3 10 9 8 rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                      · rcases e22 G with r2_8|b2_8
                        · rcases e17 G with r1_10|b1_10
                          · rcases e46 G with r7_9|b7_9
                            · exact Or.inl (cyc8 1 3 8 2 6 7 9 10 rfl r1_3 r3_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_9 r9_10 (r10_1 G r1_10))
                            · exact Or.inr (cyc9 0 1 7 9 8 5 4 6 10 rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 1 10 5 8 4 6 7 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_8 (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 7 2 8 5 4 6 10 rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                    · rcases e46 G with r7_9|b7_9
                      · rcases e47 G with r7_10|b7_10
                        · rcases e9 G with r1_2|b1_2
                          · exact Or.inl (cyc8 1 2 3 10 7 6 9 8 rfl r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (cyc9 0 1 2 7 5 8 4 6 10 rfl (b0_1 G) b1_2 b2_7 (b7_5 G b5_7) b5_8 (b8_4 G b4_8) b4_6 b6_10 (b10_0 G b0_10))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e11 G with r1_4|b1_4
                            · rcases e45 G with r7_8|b7_8
                              · rcases e26 G with r3_5|b3_5
                                · exact Or.inl (cyc8 0 1 4 5 3 8 7 9 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_7 G r7_8) r7_9 (r9_0 G r0_9))
                                · exact Or.inr (cyc9 0 2 3 5 8 4 6 7 10 rfl b0_2 (b2_3 G) b3_5 b5_8 (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                              · rcases e26 G with r3_5|b3_5
                                · rcases e13 G with r1_6|b1_6
                                  · exact Or.inl (cyc8 1 4 5 3 2 9 7 6 rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                                  · exact Or.inr (cyc9 0 1 6 2 7 8 4 5 10 rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_7 b7_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_0 G b0_10))
                                · exact Or.inr (cyc9 0 2 3 5 4 8 7 6 10 rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                            · exact Or.inr (cyc9 0 1 4 8 5 7 2 6 10 rfl (b0_1 G) b1_4 b4_8 (b8_5 G b5_8) b5_7 (b7_2 G b2_7) b2_6 b6_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 2 6 7 10 5 4 8 9 rfl b0_2 b2_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (cyc9 0 2 6 4 8 9 7 5 10 rfl b0_2 b2_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) b5_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 1 3 2 7 5 4 6 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 4 5 8 9 2 7 6 10 rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
          · rcases e42 G with r6_8|b6_8
            · rcases e35 G with r4_9|b4_9
              · rcases e12 G with r1_5|b1_5
                · rcases e14 G with r1_7|b1_7
                  · exact Or.inl (cyc8 1 5 4 9 3 8 6 7 rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                  · exact Or.inr (cyc9 0 1 7 6 4 5 10 3 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 5 4 6 7 2 3 10 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 2 7 6 4 9 8 5 10 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
            · exact Or.inr (cyc9 0 4 5 8 6 7 2 3 10 rfl b0_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
      · exact Or.inr (cyc9 0 2 7 6 4 5 8 9 10 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_0 G b0_10))
  · rcases e11 G with r1_4|b1_4
    · rcases e28 G with r3_7|b3_7
      · rcases e41 G with r5_10|b5_10
        · rcases e49 G with r9_10|b9_10
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (cyc8 0 1 4 5 10 9 8 3 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
            · exact Or.inr (cyc9 0 3 2 7 5 8 9 6 4 rfl b0_3 (b3_2 G) b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))
          · rcases e44 G with r6_10|b6_10
            · exact Or.inl (cyc8 1 4 5 10 6 7 3 8 rfl r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_1 G r1_8))
            · exact Or.inr (cyc9 0 2 7 5 8 9 10 6 4 rfl b0_2 b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
        · rcases e48 G with r8_10|b8_10
          · rcases e44 G with r6_10|b6_10
            · rcases e36 G with r4_10|b4_10
              · exact Or.inl (cyc8 1 4 10 6 7 3 8 9 rfl r1_4 r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
              · exact Or.inr (cyc9 0 2 7 6 9 8 5 10 4 rfl b0_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_4 G b4_10) (b4_0 G b0_4))
            · rcases e17 G with r1_10|b1_10
              · rcases e47 G with r7_10|b7_10
                · rcases e36 G with r4_10|b4_10
                  · rcases e1 G with r0_3|b0_3
                    · rcases e49 G with r9_10|b9_10
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (cyc8 0 1 8 3 7 10 4 5 rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e34 G with r4_8|b4_8
                          · exact Or.inl (cyc8 0 1 4 8 9 10 7 3 rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                          · exact Or.inr (cyc9 0 2 7 5 10 6 9 8 4 rfl b0_2 b2_7 (b7_5 G b5_7) b5_10 (b10_6 G b6_10) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                      · exact Or.inr (cyc9 0 2 7 5 8 9 10 6 4 rfl b0_2 b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (cyc9 0 3 2 7 5 8 9 6 4 rfl b0_3 (b3_2 G) b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (cyc9 0 2 7 5 8 9 6 10 4 rfl b0_2 b2_7 (b7_5 G b5_7) b5_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (cyc9 0 2 7 10 5 8 9 6 4 rfl b0_2 b2_7 b7_10 (b10_5 G b5_10) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))
              · exact Or.inr (cyc9 0 1 10 5 8 9 6 7 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 2 7 5 10 8 9 6 4 rfl b0_2 b2_7 (b7_5 G b5_7) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))
      · exact Or.inr (cyc9 0 2 3 7 5 8 9 6 4 rfl b0_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))
    · exact Or.inr (cyc9 0 1 4 5 8 9 6 7 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))

theorem b89_138 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (b3_9 : G.blue 3 9) (r1_5 : G.red 1 5) (r7_9 : G.red 7 9) (r4_8 : G.red 4 8) (b0_6 : G.blue 0 6) (r5_10 : G.red 5 10) (r7_8 : G.red 7 8) (b6_10 : G.blue 6 10) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e48 G with r8_10|b8_10
  · rcases e31 G with r3_10|b3_10
    · rcases e21 G with r2_7|b2_7
      · exact Or.inl (cyc8 1 5 10 3 2 7 9 8 rfl r1_5 r5_10 (r10_3 G r3_10) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_1 G r1_8))
      · rcases e27 G with r3_6|b3_6
        · exact Or.inl (cyc8 1 5 10 3 6 7 9 8 rfl r1_5 r5_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e16 G with r1_9|b1_9
          · rcases e28 G with r3_7|b3_7
            · exact Or.inl (cyc8 1 5 4 8 10 3 7 9 rfl r1_5 (r5_4 G) r4_8 r8_10 (r10_3 G r3_10) r3_7 r7_9 (r9_1 G r1_9))
            · rcases e40 G with r5_9|b5_9
              · rcases e18 G with r2_4|b2_4
                · exact Or.inl (cyc8 1 5 4 2 3 10 8 9 rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e49 G with r9_10|b9_10
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (cyc8 0 1 5 4 8 9 10 3 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e9 G with r1_2|b1_2
                      · exact Or.inl (cyc8 1 2 3 10 5 4 8 9 rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e38 G with r5_7|b5_7
                        · rcases e6 G with r0_8|b0_8
                          · rcases e25 G with r3_4|b3_4
                            · exact Or.inl (cyc8 0 1 5 4 3 10 9 8 rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e22 G with r2_8|b2_8
                              · exact Or.inl (cyc8 0 1 5 9 10 3 2 8 rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · rcases e36 G with r4_10|b4_10
                                · exact Or.inl (cyc8 0 1 5 4 10 9 7 8 rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                                · exact Or.inr (cyc9 0 1 2 8 9 3 4 10 6 rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_4 b4_10 (b10_6 G b6_10) (b6_0 G b0_6))
                          · exact Or.inr (cyc9 0 1 2 4 6 7 3 9 8 rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e22 G with r2_8|b2_8
                          · exact Or.inl (cyc8 1 5 4 8 2 3 10 9 rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_1 G r1_9))
                          · exact Or.inr (cyc9 0 2 8 9 3 7 5 4 6 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · rcases e36 G with r4_10|b4_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (cyc8 0 1 9 7 8 4 10 5 rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_8 (r8_4 G r4_8) r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                      · exact Or.inr (cyc9 0 2 7 3 9 10 6 4 5 rfl b0_2 b2_7 (b7_3 G b3_7) b3_9 b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e9 G with r1_2|b1_2
                      · exact Or.inl (cyc8 1 2 3 10 5 4 8 9 rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (cyc9 0 1 2 4 10 9 3 7 6 rfl (b0_1 G) b1_2 b2_4 b4_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e9 G with r1_2|b1_2
                · exact Or.inl (cyc8 1 2 3 10 5 4 8 9 rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                · exact Or.inr (cyc9 0 1 2 7 3 9 5 4 6 rfl (b0_1 G) b1_2 b2_7 (b7_3 G b3_7) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
          · rcases e33 G with r4_7|b4_7
            · rcases e38 G with r5_7|b5_7
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (cyc8 0 1 5 4 7 8 10 3 rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                · rcases e40 G with r5_9|b5_9
                  · rcases e9 G with r1_2|b1_2
                    · exact Or.inl (cyc8 1 2 3 10 5 4 7 8 rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 r7_8 (r8_1 G r1_8))
                    · rcases e36 G with r4_10|b4_10
                      · rcases e10 G with r1_3|b1_3
                        · exact Or.inl (cyc8 1 3 10 4 5 7 9 8 rfl r1_3 r3_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (cyc8 0 1 8 9 7 4 10 5 rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                          · exact Or.inr (cyc9 0 1 9 3 2 7 6 4 5 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e49 G with r9_10|b9_10
                        · rcases e26 G with r3_5|b3_5
                          · exact Or.inl (cyc8 1 5 3 10 9 7 4 8 rfl r1_5 (r5_3 G r3_5) r3_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_4 G r4_7) r4_8 (r8_1 G r1_8))
                          · exact Or.inr (cyc9 0 1 2 7 6 10 4 5 3 rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                        · exact Or.inr (cyc9 0 1 2 7 6 4 10 9 3 rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_0 G b0_3))
                  · exact Or.inr (cyc9 0 1 9 5 4 6 7 2 3 rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (cyc9 0 1 9 3 2 7 5 4 6 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
            · rcases e37 G with r5_6|b5_6
              · rcases e36 G with r4_10|b4_10
                · rcases e19 G with r2_5|b2_5
                  · exact Or.inl (cyc8 2 3 10 4 8 7 6 5 rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                  · exact Or.inr (cyc9 0 1 9 3 2 5 4 7 6 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (cyc9 0 1 9 3 2 7 4 10 6 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_4 G b4_7) b4_10 (b10_6 G b6_10) (b6_0 G b0_6))
              · exact Or.inr (cyc9 0 1 9 3 2 7 4 5 6 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_6 (b6_0 G b0_6))
    · rcases e40 G with r5_9|b5_9
      · rcases e24 G with r2_10|b2_10
        · rcases e28 G with r3_7|b3_7
          · exact Or.inl (cyc8 1 5 9 7 3 2 10 8 rfl r1_5 r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_1 G r1_8))
          · rcases e20 G with r2_6|b2_6
            · exact Or.inl (cyc8 1 5 9 7 6 2 10 8 rfl r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_10 (r10_8 G r8_10) (r8_1 G r1_8))
            · rcases e11 G with r1_4|b1_4
              · rcases e21 G with r2_7|b2_7
                · exact Or.inl (cyc8 1 4 5 9 7 2 10 8 rfl r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_1 G r1_8))
                · rcases e16 G with r1_9|b1_9
                  · rcases e25 G with r3_4|b3_4
                    · exact Or.inl (cyc8 1 4 3 2 10 5 9 8 rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e18 G with r2_4|b2_4
                        · exact Or.inl (cyc8 0 1 4 2 10 5 9 8 rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e17 G with r1_10|b1_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (cyc8 0 1 4 5 10 8 9 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                            · rcases e49 G with r9_10|b9_10
                              · exact Or.inl (cyc8 0 1 4 5 10 9 7 8 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e22 G with r2_8|b2_8
                                  · exact Or.inl (cyc8 0 1 9 7 8 2 10 5 rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_8 (r8_2 G r2_8) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                  · exact Or.inr (cyc9 0 2 8 9 10 3 4 6 7 rfl b0_2 b2_8 (b8_9 G) b9_10 (b10_3 G b3_10) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (cyc9 0 2 7 3 9 10 6 4 5 rfl b0_2 b2_7 (b7_3 G b3_7) b3_9 b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · rcases e49 G with r9_10|b9_10
                            · exact Or.inl (cyc8 0 1 4 5 10 9 7 8 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                            · exact Or.inr (cyc9 0 1 10 9 3 4 2 7 6 rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_4 (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e19 G with r2_5|b2_5
                        · exact Or.inl (cyc8 1 4 5 2 10 8 7 9 rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) r7_9 (r9_1 G r1_9))
                        · exact Or.inr (cyc9 0 2 5 4 6 7 3 9 8 rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e33 G with r4_7|b4_7
                    · rcases e19 G with r2_5|b2_5
                      · exact Or.inl (cyc8 1 4 7 9 5 2 10 8 rfl r1_4 r4_7 r7_9 (r9_5 G r5_9) (r5_2 G r2_5) r2_10 (r10_8 G r8_10) (r8_1 G r1_8))
                      · exact Or.inr (cyc9 0 1 9 3 7 2 5 4 6 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_7 (b7_2 G b2_7) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (cyc9 0 1 9 3 10 6 4 7 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) b4_7 (b7_2 G b2_7) (b2_0 G b0_2))
              · rcases e49 G with r9_10|b9_10
                · rcases e22 G with r2_8|b2_8
                  · rcases e38 G with r5_7|b5_7
                    · rcases e10 G with r1_3|b1_3
                      · exact Or.inl (cyc8 1 3 2 8 7 9 10 5 rfl r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) r7_9 r9_10 (r10_5 G r5_10) (r5_1 G r1_5))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (cyc8 0 1 5 4 8 10 2 3 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e19 G with r2_5|b2_5
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (cyc8 0 1 5 2 8 10 9 7 rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                            · rcases e23 G with r2_9|b2_9
                              · rcases e13 G with r1_6|b1_6
                                · exact Or.inl (cyc8 1 5 2 8 10 9 7 6 rfl r1_5 (r5_2 G r2_5) r2_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (cyc8 0 1 5 2 9 7 8 4 rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_7 G r7_9) r7_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (cyc8 0 1 5 2 10 9 7 8 rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_9 G r9_10) (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                                    · rcases e33 G with r4_7|b4_7
                                      · exact Or.inl (cyc8 1 5 2 10 9 7 4 8 rfl r1_5 (r5_2 G r2_5) r2_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_4 G r4_7) r4_8 (r8_1 G r1_8))
                                      · exact Or.inr (cyc9 0 1 4 7 6 2 3 9 8 rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e36 G with r4_10|b4_10
                                · rcases e35 G with r4_9|b4_9
                                  · exact Or.inl (cyc8 1 5 2 10 4 9 7 8 rfl r1_5 (r5_2 G r2_5) r2_10 (r10_4 G r4_10) r4_9 (r9_7 G r7_9) r7_8 (r8_1 G r1_8))
                                  · exact Or.inr (cyc9 0 1 4 9 2 3 10 6 7 rfl (b0_1 G) b1_4 b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (cyc9 0 1 4 10 3 9 2 6 7 rfl (b0_1 G) b1_4 b4_10 (b10_3 G b3_10) b3_9 (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · rcases e14 G with r1_7|b1_7
                            · exact Or.inl (cyc8 1 5 4 8 2 10 9 7 rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) r2_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_1 G r1_7))
                            · exact Or.inr (cyc9 0 1 7 3 10 6 4 5 2 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 4 5 7 3 10 6 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) b3_10 (b10_6 G b6_10) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 4 6 7 3 9 8 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · rcases e21 G with r2_7|b2_7
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (cyc8 0 1 5 9 7 2 10 8 rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · exact Or.inr (cyc9 0 1 4 6 2 3 10 9 8 rfl (b0_1 G) b1_4 b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (cyc9 0 1 4 6 10 9 3 7 2 rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_2 G b2_7) (b2_0 G b0_2))
        · rcases e11 G with r1_4|b1_4
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (cyc8 0 1 4 5 10 8 9 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
            · rcases e35 G with r4_9|b4_9
              · rcases e19 G with r2_5|b2_5
                · rcases e28 G with r3_7|b3_7
                  · exact Or.inl (cyc8 1 4 5 2 3 7 9 8 rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e20 G with r2_6|b2_6
                    · exact Or.inl (cyc8 1 4 5 2 6 7 9 8 rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                    · rcases e22 G with r2_8|b2_8
                      · rcases e13 G with r1_6|b1_6
                        · exact Or.inl (cyc8 1 4 5 2 8 9 7 6 rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                        · rcases e38 G with r5_7|b5_7
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (cyc8 0 1 4 5 7 8 2 3 rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e10 G with r1_3|b1_3
                              · exact Or.inl (cyc8 1 3 2 5 4 9 7 8 rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_8 (r8_1 G r1_8))
                              · rcases e49 G with r9_10|b9_10
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (cyc8 0 1 4 5 2 8 9 10 rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                  · rcases e33 G with r4_7|b4_7
                                    · exact Or.inl (cyc8 1 4 7 9 10 5 2 8 rfl r1_4 r4_7 r7_9 r9_10 (r10_5 G r5_10) (r5_2 G r2_5) r2_8 (r8_1 G r1_8))
                                    · rcases e37 G with r5_6|b5_6
                                      · exact Or.inl (cyc8 1 4 5 6 7 9 10 8 rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_1 G r1_8))
                                      · exact Or.inr (cyc9 0 1 3 2 10 6 5 4 7 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_7 (b7_0 G b0_7))
                                · rcases e18 G with r2_4|b2_4
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (cyc8 0 1 4 2 8 7 9 5 rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_7 G r7_8) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                    · exact Or.inr (cyc9 0 1 3 9 10 2 6 4 5 rfl (b0_1 G) b1_3 b3_9 b9_10 (b10_2 G b2_10) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (cyc9 0 1 3 9 10 2 4 6 7 rfl (b0_1 G) b1_3 b3_9 b9_10 (b10_2 G b2_10) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (cyc9 0 1 6 4 5 7 3 10 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) b3_10 (b10_2 G b2_10) (b2_0 G b0_2))
                      · rcases e17 G with r1_10|b1_10
                        · rcases e36 G with r4_10|b4_10
                          · rcases e21 G with r2_7|b2_7
                            · exact Or.inl (cyc8 1 4 5 2 7 9 8 10 rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_7 r7_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (cyc8 0 1 4 9 7 8 10 5 rfl (r0_1 G) r1_4 r4_9 (r9_7 G r7_9) r7_8 r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                              · exact Or.inr (cyc9 0 2 8 9 3 7 6 4 5 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (cyc9 0 2 8 9 3 10 4 6 7 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 1 10 2 8 9 3 7 6 rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e10 G with r1_3|b1_3
                  · rcases e6 G with r0_8|b0_8
                    · rcases e28 G with r3_7|b3_7
                      · exact Or.inl (cyc8 0 1 3 7 9 5 4 8 rfl (r0_1 G) r1_3 r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                      · rcases e49 G with r9_10|b9_10
                        · exact Or.inl (cyc8 0 1 4 5 10 9 7 8 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                        · exact Or.inr (cyc9 0 2 5 4 6 10 9 3 7 rfl b0_2 b2_5 (b5_4 G) b4_6 b6_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (cyc9 0 2 5 4 6 10 3 9 8 rfl b0_2 b2_5 (b5_4 G) b4_6 b6_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (cyc9 0 1 3 10 2 5 4 6 7 rfl (b0_1 G) b1_3 b3_10 (b10_2 G b2_10) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e9 G with r1_2|b1_2
                · rcases e19 G with r2_5|b2_5
                  · rcases e28 G with r3_7|b3_7
                    · exact Or.inl (cyc8 1 2 3 7 8 9 5 4 rfl r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                    · rcases e17 G with r1_10|b1_10
                      · rcases e22 G with r2_8|b2_8
                        · rcases e47 G with r7_10|b7_10
                          · exact Or.inl (cyc8 1 2 5 4 8 9 7 10 rfl r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_1 G r1_10))
                          · rcases e37 G with r5_6|b5_6
                            · exact Or.inl (cyc8 1 2 5 6 7 9 8 4 rfl r1_2 r2_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4))
                            · exact Or.inr (cyc9 0 2 3 9 4 5 6 10 7 rfl b0_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 b6_10 (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 2 8 9 4 6 10 3 7 rfl b0_2 b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_10 (b10_3 G b3_10) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (cyc9 0 1 10 2 3 9 4 6 7 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 0 2 5 4 9 3 10 6 7 rfl b0_2 b2_5 (b5_4 G) b4_9 (b9_3 G b3_9) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (cyc9 0 1 2 10 3 9 4 6 7 rfl (b0_1 G) b1_2 b2_10 (b10_3 G b3_10) b3_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e47 G with r7_10|b7_10
            · rcases e22 G with r2_8|b2_8
              · rcases e16 G with r1_9|b1_9
                · rcases e28 G with r3_7|b3_7
                  · exact Or.inl (cyc8 1 5 4 8 2 3 7 9 rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_9 (r9_1 G r1_9))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (cyc8 0 1 9 7 10 5 4 8 rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                    · exact Or.inr (cyc9 0 1 4 6 10 2 3 9 8 rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e26 G with r3_5|b3_5
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (cyc8 0 1 5 3 2 8 9 7 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                    · exact Or.inr (cyc9 0 2 10 3 9 1 4 6 7 rfl b0_2 b2_10 (b10_3 G b3_10) b3_9 (b9_1 G b1_9) b1_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 0 1 9 3 5 4 6 10 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
              · exact Or.inr (cyc9 0 1 4 6 10 3 9 8 2 rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · rcases e23 G with r2_9|b2_9
              · rcases e26 G with r3_5|b3_5
                · rcases e35 G with r4_9|b4_9
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (cyc8 0 1 5 3 2 9 4 8 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_4 G r4_9) r4_8 (r8_0 G r0_8))
                    · exact Or.inr (cyc9 0 1 4 6 7 10 3 9 8 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (cyc9 0 1 4 9 3 2 10 7 6 rfl (b0_1 G) b1_4 b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (cyc9 0 1 4 5 3 2 10 7 6 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (cyc9 0 1 4 6 7 10 3 9 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) b3_9 (b9_2 G b2_9) (b2_0 G b0_2))
      · rcases e9 G with r1_2|b1_2
        · rcases e47 G with r7_10|b7_10
          · rcases e18 G with r2_4|b2_4
            · exact Or.inl (cyc8 1 2 4 5 10 7 9 8 rfl r1_2 r2_4 (r4_5 G) r5_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
            · rcases e16 G with r1_9|b1_9
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (cyc8 0 1 9 7 10 5 4 8 rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                · exact Or.inr (cyc9 0 2 3 10 6 4 5 9 8 rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (cyc9 0 1 9 5 4 2 3 10 6 rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_0 G b0_6))
          · rcases e21 G with r2_7|b2_7
            · rcases e11 G with r1_4|b1_4
              · exact Or.inl (cyc8 1 2 7 9 8 10 5 4 rfl r1_2 r2_7 r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4))
              · exact Or.inr (cyc9 0 1 4 5 9 3 10 7 6 rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (cyc9 0 2 7 10 3 9 5 4 6 rfl b0_2 b2_7 b7_10 (b10_3 G b3_10) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e24 G with r2_10|b2_10
          · rcases e5 G with r0_7|b0_7
            · rcases e17 G with r1_10|b1_10
              · exact Or.inl (cyc8 0 1 10 5 4 8 9 7 rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
              · exact Or.inr (cyc9 0 1 10 6 4 5 9 3 2 rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (cyc9 0 1 2 3 9 5 4 6 7 rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (cyc9 0 1 2 10 3 9 5 4 6 rfl (b0_1 G) b1_2 b2_10 (b10_3 G b3_10) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
  · rcases e47 G with r7_10|b7_10
    · rcases e11 G with r1_4|b1_4
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (cyc8 0 1 4 8 9 7 10 5 rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
        · exact Or.inr (cyc9 0 2 3 9 8 10 6 4 5 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (cyc9 0 1 4 6 10 8 9 3 2 rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e25 G with r3_4|b3_4
      · rcases e19 G with r2_5|b2_5
        · rcases e14 G with r1_7|b1_7
          · exact Or.inl (cyc8 1 5 2 3 4 8 9 7 rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
          · exact Or.inr (cyc9 0 1 7 6 10 8 9 3 2 rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (cyc9 2 3 9 8 10 7 6 4 5 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
      · rcases e19 G with r2_5|b2_5
        · rcases e7 G with r0_9|b0_9
          · rcases e21 G with r2_7|b2_7
            · exact Or.inl (cyc8 0 1 8 4 5 2 7 9 rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_7 r7_9 (r9_0 G r0_9))
            · exact Or.inr (cyc9 0 2 7 10 8 9 3 4 6 rfl b0_2 b2_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_4 b4_6 (b6_0 G b0_6))
          · exact Or.inr (cyc9 0 2 3 4 6 7 10 8 9 rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (cyc9 0 2 5 4 3 9 8 10 6 rfl b0_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_0 G b0_6))

theorem b89_139 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (b3_9 : G.blue 3 9) (r1_5 : G.red 1 5) (r7_9 : G.red 7 9) (r4_8 : G.red 4 8) (b0_6 : G.blue 0 6) (b5_10 : G.blue 5 10) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e28 G with r3_7|b3_7
  · rcases e9 G with r1_2|b1_2
    · exact Or.inl (cyc8 1 2 3 7 9 8 4 5 rfl r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
    · rcases e26 G with r3_5|b3_5
      · rcases e49 G with r9_10|b9_10
        · rcases e48 G with r8_10|b8_10
          · rcases e17 G with r1_10|b1_10
            · exact Or.inl (cyc8 1 8 4 5 3 7 9 10 rfl r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 r7_9 r9_10 (r10_1 G r1_10))
            · rcases e43 G with r6_9|b6_9
              · exact Or.inl (cyc8 1 5 3 7 6 9 10 8 rfl r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_1 G r1_8))
              · exact Or.inr (cyc9 0 1 10 5 4 6 9 3 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 2 3 9 8 10 5 4 6 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
        · exact Or.inr (cyc9 0 1 2 3 9 10 5 4 6 rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
      · rcases e18 G with r2_4|b2_4
        · exact Or.inl (cyc8 1 5 4 2 3 7 9 8 rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (cyc8 0 1 5 4 8 9 7 3 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
          · rcases e48 G with r8_10|b8_10
            · rcases e49 G with r9_10|b9_10
              · rcases e47 G with r7_10|b7_10
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (cyc8 0 1 5 4 8 9 10 7 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                  · rcases e13 G with r1_6|b1_6
                    · exact Or.inl (cyc8 1 5 4 8 9 10 7 6 rfl r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                    · rcases e45 G with r7_8|b7_8
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (cyc8 0 1 5 4 8 7 9 10 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_9 r9_10 (r10_0 G r0_10))
                        · rcases e16 G with r1_9|b1_9
                          · rcases e25 G with r3_4|b3_4
                            · exact Or.inl (cyc8 1 5 4 3 7 8 10 9 rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_8 r8_10 (r10_9 G r9_10) (r9_1 G r1_9))
                            · exact Or.inr (cyc9 0 7 6 1 2 3 4 5 10 rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 2 1 9 3 5 4 6 7 rfl b0_2 (b2_1 G b1_2) b1_9 (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (cyc9 0 1 2 4 5 3 9 8 7 rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (cyc9 0 1 2 4 6 7 10 5 3 rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_3 G b3_5) (b3_0 G b0_3))
              · exact Or.inr (cyc9 0 1 2 3 9 10 5 4 6 rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (cyc9 0 1 2 4 5 10 8 9 3 rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
  · rcases e17 G with r1_10|b1_10
    · rcases e24 G with r2_10|b2_10
      · rcases e47 G with r7_10|b7_10
        · rcases e49 G with r9_10|b9_10
          · rcases e48 G with r8_10|b8_10
            · rcases e26 G with r3_5|b3_5
              · exact Or.inl (cyc8 1 5 3 2 10 7 9 8 rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e18 G with r2_4|b2_4
                · exact Or.inl (cyc8 1 5 4 2 10 7 9 8 rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
                · rcases e14 G with r1_7|b1_7
                  · rcases e39 G with r5_8|b5_8
                    · rcases e25 G with r3_4|b3_4
                      · exact Or.inl (cyc8 1 5 4 3 2 10 9 7 rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_1 G r1_7))
                      · rcases e19 G with r2_5|b2_5
                        · exact Or.inl (cyc8 1 7 9 8 4 5 2 10 rfl r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_1 G r1_10))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e16 G with r1_9|b1_9
                            · rcases e37 G with r5_6|b5_6
                              · exact Or.inl (cyc8 0 1 5 6 7 9 10 8 rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e22 G with r2_8|b2_8
                                · exact Or.inl (cyc8 1 5 4 8 2 10 7 9 rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) r2_10 (r10_7 G r7_10) r7_9 (r9_1 G r1_9))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (cyc8 0 1 5 4 8 9 7 10 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                                  · exact Or.inr (cyc9 0 2 8 9 3 4 6 5 10 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_4 b4_6 (b6_5 G b5_6) b5_10 (b10_0 G b0_10))
                            · exact Or.inr (cyc9 0 1 9 3 7 6 4 5 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 2 5 4 6 7 3 9 8 rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 2 4 5 8 9 3 7 6 rfl b0_2 b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e40 G with r5_9|b5_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (cyc8 0 1 10 7 9 5 4 8 rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                      · exact Or.inr (cyc9 0 1 7 6 4 2 3 9 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 1 7 6 4 5 9 3 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (cyc9 0 2 3 9 8 10 5 4 6 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
          · rcases e18 G with r2_4|b2_4
            · exact Or.inl (cyc8 1 5 4 2 10 7 9 8 rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
            · exact Or.inr (cyc9 0 2 4 5 10 9 3 7 6 rfl b0_2 b2_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e23 G with r2_9|b2_9
          · rcases e48 G with r8_10|b8_10
            · rcases e35 G with r4_9|b4_9
              · rcases e39 G with r5_8|b5_8
                · rcases e13 G with r1_6|b1_6
                  · exact Or.inl (cyc8 1 5 8 10 2 9 7 6 rfl r1_5 r5_8 r8_10 (r10_2 G r2_10) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                  · exact Or.inr (cyc9 0 1 6 4 5 10 7 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 2 3 9 8 5 10 7 6 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (cyc9 0 2 3 9 4 5 10 7 6 rfl b0_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (cyc9 0 2 3 9 8 10 5 4 6 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
          · exact Or.inr (cyc9 0 2 9 3 7 10 5 4 6 rfl b0_2 b2_9 (b9_3 G b3_9) b3_7 b7_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
      · rcases e44 G with r6_10|b6_10
        · exact Or.inl (cyc8 1 5 4 8 9 7 6 10 rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_1 G r1_10))
        · rcases e39 G with r5_8|b5_8
          · rcases e35 G with r4_9|b4_9
            · rcases e5 G with r0_7|b0_7
              · rcases e48 G with r8_10|b8_10
                · exact Or.inl (cyc8 0 1 10 8 5 4 9 7 rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_0 G r0_7))
                · exact Or.inr (cyc9 0 2 3 9 8 10 5 4 6 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
              · rcases e10 G with r1_3|b1_3
                · rcases e23 G with r2_9|b2_9
                  · rcases e45 G with r7_8|b7_8
                    · exact Or.inl (cyc8 1 3 2 9 7 8 4 5 rfl r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (cyc9 2 3 9 8 7 6 4 5 10 rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10))
                  · exact Or.inr (cyc9 0 6 4 5 10 2 9 3 7 rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) b2_9 (b9_3 G b3_9) b3_7 (b7_0 G b0_7))
                · exact Or.inr (cyc9 0 1 3 2 10 5 4 6 7 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (cyc9 0 2 10 5 4 9 3 7 6 rfl b0_2 b2_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (cyc9 0 2 10 5 8 9 3 7 6 rfl b0_2 b2_10 (b10_5 G b5_10) b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (cyc9 0 1 10 5 4 6 7 3 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b89_140 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (b3_9 : G.blue 3 9) (r1_5 : G.red 1 5) (r7_9 : G.red 7 9) (b4_8 : G.blue 4 8) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e21 G with r2_7|b2_7
  · rcases e3 G with r0_5|b0_5
    · rcases e26 G with r3_5|b3_5
      · exact Or.inl (cyc8 0 1 8 9 7 2 3 5 rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
      · rcases e13 G with r1_6|b1_6
        · rcases e5 G with r0_7|b0_7
          · rcases e25 G with r3_4|b3_4
            · exact Or.inl (cyc8 0 1 6 7 2 3 4 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
            · rcases e17 G with r1_10|b1_10
              · rcases e18 G with r2_4|b2_4
                · exact Or.inl (cyc8 0 1 8 9 7 2 4 5 rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e8 G with r0_10|b0_10
                  · rcases e31 G with r3_10|b3_10
                    · exact Or.inl (cyc8 0 1 8 9 7 2 3 10 rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · rcases e24 G with r2_10|b2_10
                      · exact Or.inl (cyc8 0 5 1 8 9 7 2 10 rfl r0_5 (r5_1 G r1_5) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_10 (r10_0 G r0_10))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e47 G with r7_10|b7_10
                          · rcases e39 G with r5_8|b5_8
                            · exact Or.inl (cyc8 0 5 8 9 7 6 1 10 rfl r0_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6) r1_10 (r10_0 G r0_10))
                            · rcases e44 G with r6_10|b6_10
                              · exact Or.inl (cyc8 0 5 1 8 9 7 6 10 rfl r0_5 (r5_1 G r1_5) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e38 G with r5_7|b5_7
                                  · rcases e16 G with r1_9|b1_9
                                    · rcases e22 G with r2_8|b2_8
                                      · exact Or.inl (cyc8 0 5 1 6 7 2 8 9 rfl r0_5 (r5_1 G r1_5) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e10 G with r1_3|b1_3
                                        · exact Or.inl (cyc8 0 5 7 2 3 1 8 9 rfl r0_5 r5_7 (r7_2 G r2_7) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (cyc9 0 1 3 5 8 4 6 10 2 rfl (b0_1 G) b1_3 b3_5 b5_8 (b8_4 G b4_8) b4_6 b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                    · exact Or.inr (cyc9 0 1 9 3 5 4 6 10 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (cyc9 2 3 9 8 4 5 7 6 10 rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10))
                                · exact Or.inr (cyc9 0 2 3 10 6 4 5 8 9 rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e37 G with r5_6|b5_6
                            · exact Or.inl (cyc8 0 5 6 7 9 8 1 10 rfl r0_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_0 G r0_10))
                            · exact Or.inr (cyc9 2 3 9 8 4 5 6 7 10 rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10))
                        · rcases e48 G with r8_10|b8_10
                          · exact Or.inl (cyc8 0 5 1 6 7 9 8 10 rfl r0_5 (r5_1 G r1_5) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (cyc9 0 2 10 8 9 3 5 4 6 rfl b0_2 b2_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                  · rcases e44 G with r6_10|b6_10
                    · rcases e41 G with r5_10|b5_10
                      · exact Or.inl (cyc8 0 1 8 9 7 6 10 5 rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
                      · rcases e42 G with r6_8|b6_8
                        · exact Or.inl (cyc8 0 5 1 10 6 8 9 7 rfl r0_5 (r5_1 G r1_5) r1_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                        · exact Or.inr (cyc9 0 2 3 9 8 6 4 5 10 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                    · rcases e19 G with r2_5|b2_5
                      · rcases e42 G with r6_8|b6_8
                        · exact Or.inl (cyc8 0 1 6 8 9 7 2 5 rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_5 (r5_0 G r0_5))
                        · exact Or.inr (cyc9 0 2 4 5 3 9 8 6 10 rfl b0_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 2 5 3 9 8 4 6 10 rfl b0_2 b2_5 (b5_3 G b3_5) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 b6_10 (b10_0 G b0_10))
              · rcases e44 G with r6_10|b6_10
                · rcases e41 G with r5_10|b5_10
                  · exact Or.inl (cyc8 0 1 8 9 7 6 10 5 rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
                  · exact Or.inr (cyc9 0 1 10 5 4 8 9 3 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 10 6 4 8 9 3 2 rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e19 G with r2_5|b2_5
            · rcases e43 G with r6_9|b6_9
              · exact Or.inl (cyc8 0 1 8 9 6 7 2 5 rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_0 G r0_5))
              · exact Or.inr (cyc9 0 2 3 5 4 8 9 6 7 rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (cyc9 0 2 5 3 9 8 4 6 7 rfl b0_2 b2_5 (b5_3 G b3_5) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e37 G with r5_6|b5_6
          · rcases e22 G with r2_8|b2_8
            · rcases e23 G with r2_9|b2_9
              · exact Or.inl (cyc8 0 1 8 2 9 7 6 5 rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
              · rcases e33 G with r4_7|b4_7
                · rcases e6 G with r0_8|b0_8
                  · rcases e14 G with r1_7|b1_7
                    · rcases e27 G with r3_6|b3_6
                      · exact Or.inl (cyc8 0 5 1 7 6 3 2 8 rfl r0_5 (r5_1 G r1_5) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                      · exact Or.inr (cyc9 0 1 6 3 5 4 8 9 2 rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 7 6 4 5 3 9 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 6 4 5 3 2 9 8 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (cyc9 0 1 6 7 4 5 3 9 2 rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (cyc9 0 1 6 4 5 3 9 8 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 1 6 5 4 8 9 3 2 rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e37 G with r5_6|b5_6
      · rcases e28 G with r3_7|b3_7
        · rcases e20 G with r2_6|b2_6
          · exact Or.inl (cyc8 1 5 6 2 3 7 9 8 rfl r1_5 r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_1 G r1_8))
          · rcases e10 G with r1_3|b1_3
            · rcases e5 G with r0_7|b0_7
              · rcases e35 G with r4_9|b4_9
                · exact Or.inl (cyc8 0 1 8 9 4 5 6 7 rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e48 G with r8_10|b8_10
                  · rcases e41 G with r5_10|b5_10
                    · exact Or.inl (cyc8 1 3 2 7 6 5 10 8 rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_8 G r8_10) (r8_1 G r1_8))
                    · rcases e31 G with r3_10|b3_10
                      · exact Or.inl (cyc8 1 3 10 8 9 7 6 5 rfl r1_3 r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                      · exact Or.inr (cyc9 0 2 6 4 8 9 3 10 5 rfl b0_2 b2_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_5 G b5_10) (b5_0 G b0_5))
                  · rcases e44 G with r6_10|b6_10
                    · rcases e31 G with r3_10|b3_10
                      · exact Or.inl (cyc8 0 1 5 6 10 3 2 7 rfl (r0_1 G) r1_5 r5_6 r6_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (cyc8 0 7 2 3 1 5 6 10 rfl r0_7 (r7_2 G r2_7) (r2_3 G) (r3_1 G r1_3) r1_5 r5_6 r6_10 (r10_0 G r0_10))
                        · exact Or.inr (cyc9 0 5 4 6 2 3 9 8 10 rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (cyc9 0 2 3 9 8 10 6 4 5 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (cyc9 0 5 4 8 9 3 2 6 7 rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e22 G with r2_8|b2_8
              · rcases e16 G with r1_9|b1_9
                · exact Or.inl (cyc8 1 5 6 7 3 2 8 9 rfl r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (cyc8 0 1 5 6 7 3 2 8 rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                  · exact Or.inr (cyc9 0 5 4 6 2 3 1 9 8 rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (cyc9 0 1 3 9 8 2 6 4 5 rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e22 G with r2_8|b2_8
          · rcases e43 G with r6_9|b6_9
            · rcases e14 G with r1_7|b1_7
              · rcases e18 G with r2_4|b2_4
                · exact Or.inl (cyc8 1 5 4 2 7 6 9 8 rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                · rcases e39 G with r5_8|b5_8
                  · rcases e13 G with r1_6|b1_6
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (cyc8 0 1 5 6 9 7 2 3 rfl (r0_1 G) r1_5 r5_6 r6_9 (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · rcases e26 G with r3_5|b3_5
                        · exact Or.inl (cyc8 1 5 3 2 7 6 9 8 rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e49 G with r9_10|b9_10
                          · rcases e24 G with r2_10|b2_10
                            · exact Or.inl (cyc8 1 5 6 7 2 10 9 8 rfl r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                            · rcases e17 G with r1_10|b1_10
                              · exact Or.inl (cyc8 1 5 6 7 2 8 9 10 rfl r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                              · exact Or.inr (cyc9 0 1 10 2 3 7 6 4 5 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · rcases e24 G with r2_10|b2_10
                            · rcases e47 G with r7_10|b7_10
                              · exact Or.inl (cyc8 1 5 6 9 7 10 2 8 rfl r1_5 r5_6 r6_9 (r9_7 G r7_9) r7_10 (r10_2 G r2_10) r2_8 (r8_1 G r1_8))
                              · exact Or.inr (cyc9 0 2 3 7 10 9 8 4 5 rfl b0_2 (b2_3 G) b3_7 b7_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (cyc9 0 2 10 9 3 7 6 4 5 rfl b0_2 b2_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (cyc9 0 1 6 7 3 9 8 4 2 rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 2 4 6 7 3 9 8 5 rfl b0_2 b2_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
              · exact Or.inr (cyc9 0 1 7 6 4 8 9 3 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (cyc9 0 2 3 7 6 9 8 4 5 rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (cyc9 0 2 8 9 3 7 6 4 5 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e25 G with r3_4|b3_4
        · exact Or.inl (cyc8 1 5 4 3 2 7 9 8 rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e14 G with r1_7|b1_7
          · rcases e45 G with r7_8|b7_8
            · rcases e31 G with r3_10|b3_10
              · rcases e48 G with r8_10|b8_10
                · rcases e13 G with r1_6|b1_6
                  · rcases e49 G with r9_10|b9_10
                    · exact Or.inl (cyc8 1 6 7 2 3 10 9 8 rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                    · rcases e44 G with r6_10|b6_10
                      · exact Or.inl (cyc8 1 6 10 3 2 7 9 8 rfl r1_6 r6_10 (r10_3 G r3_10) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_1 G r1_8))
                      · exact Or.inr (cyc9 0 2 3 4 8 9 10 6 5 rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_0 G b0_5))
                  · exact Or.inr (cyc9 0 1 6 5 4 8 9 3 2 rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e41 G with r5_10|b5_10
                  · exact Or.inl (cyc8 1 5 10 3 2 7 9 8 rfl r1_5 r5_10 (r10_3 G r3_10) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e36 G with r4_10|b4_10
                    · exact Or.inl (cyc8 1 5 4 10 3 2 7 8 rfl r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_7 r7_8 (r8_1 G r1_8))
                    · exact Or.inr (cyc9 0 2 3 9 8 10 4 6 5 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_5 G b5_6) (b5_0 G b0_5))
              · rcases e24 G with r2_10|b2_10
                · rcases e49 G with r9_10|b9_10
                  · rcases e44 G with r6_10|b6_10
                    · rcases e13 G with r1_6|b1_6
                      · rcases e19 G with r2_5|b2_5
                        · exact Or.inl (cyc8 1 5 2 7 6 10 9 8 rfl r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e16 G with r1_9|b1_9
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (cyc8 0 1 6 7 9 10 2 3 rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                              · rcases e36 G with r4_10|b4_10
                                · exact Or.inl (cyc8 0 1 5 4 10 9 8 7 rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e48 G with r8_10|b8_10
                                  · rcases e43 G with r6_9|b6_9
                                    · exact Or.inl (cyc8 0 1 6 9 8 10 2 7 rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_7 (r7_0 G r0_7))
                                    · exact Or.inr (cyc9 0 2 3 10 4 8 9 6 5 rfl b0_2 (b2_3 G) b3_10 (b10_4 G b4_10) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_0 G b0_5))
                                  · exact Or.inr (cyc9 0 2 3 9 8 10 4 6 5 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_5 G b5_6) (b5_0 G b0_5))
                            · rcases e42 G with r6_8|b6_8
                              · exact Or.inl (cyc8 0 1 6 8 9 10 2 7 rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_2 G r2_10) r2_7 (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 1 9 3 4 8 6 5 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_4 b4_8 (b8_6 G b6_8) (b6_5 G b5_6) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 2 3 9 8 4 5 6 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (cyc9 0 1 6 5 4 8 9 3 2 rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e22 G with r2_8|b2_8
                        · rcases e5 G with r0_7|b0_7
                          · rcases e16 G with r1_9|b1_9
                            · rcases e36 G with r4_10|b4_10
                              · exact Or.inl (cyc8 0 1 5 4 10 2 8 7 rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 2 3 9 8 4 10 6 5 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_0 G b0_5))
                            · exact Or.inr (cyc9 0 1 9 8 4 3 10 6 5 rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) b3_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_0 G b0_5))
                          · exact Or.inr (cyc9 0 2 3 9 8 4 5 6 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 2 8 9 3 10 6 4 5 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (cyc9 0 2 3 9 8 4 5 6 10 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 b6_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 2 3 10 9 8 4 6 5 rfl b0_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_5 G b5_6) (b5_0 G b0_5))
                · exact Or.inr (cyc9 0 2 10 3 9 8 4 6 5 rfl b0_2 b2_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_5 G b5_6) (b5_0 G b0_5))
            · exact Or.inr (cyc9 0 2 3 9 8 7 6 4 5 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (cyc9 0 1 7 6 4 8 9 3 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e10 G with r1_3|b1_3
    · rcases e37 G with r5_6|b5_6
      · rcases e3 G with r0_5|b0_5
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (cyc8 0 3 1 8 9 7 6 5 rfl r0_3 (r3_1 G r1_3) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
          · rcases e47 G with r7_10|b7_10
            · rcases e39 G with r5_8|b5_8
              · rcases e24 G with r2_10|b2_10
                · exact Or.inl (cyc8 0 1 3 2 10 7 6 5 rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                · rcases e17 G with r1_10|b1_10
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (cyc8 0 5 6 7 9 8 1 10 rfl r0_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_0 G r0_10))
                    · exact Or.inr (cyc9 0 3 9 8 4 6 7 2 10 rfl b0_3 b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_0 G b0_10))
                  · rcases e49 G with r9_10|b9_10
                    · exact Or.inl (cyc8 0 1 8 9 10 7 6 5 rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                    · exact Or.inr (cyc9 0 1 10 9 8 4 6 7 2 rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (cyc9 0 2 7 6 4 5 8 9 3 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
            · rcases e19 G with r2_5|b2_5
              · exact Or.inl (cyc8 1 3 2 5 6 7 9 8 rfl r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e49 G with r9_10|b9_10
                · rcases e31 G with r3_10|b3_10
                  · exact Or.inl (cyc8 0 1 3 10 9 7 6 5 rfl (r0_1 G) r1_3 r3_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e48 G with r8_10|b8_10
                      · exact Or.inl (cyc8 0 1 5 6 7 9 8 10 rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · exact Or.inr (cyc9 2 3 9 8 10 7 6 4 5 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                    · exact Or.inr (cyc9 0 2 3 9 8 4 6 7 10 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 2 5 4 6 7 10 9 3 rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_0 G b0_3))
        · rcases e28 G with r3_7|b3_7
          · rcases e6 G with r0_8|b0_8
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (cyc8 0 6 5 1 3 7 9 8 rfl r0_6 (r6_5 G r5_6) (r5_1 G r1_5) r1_3 r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (cyc9 0 5 4 8 9 3 2 7 6 rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (cyc9 0 5 4 6 7 2 3 9 8 rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e22 G with r2_8|b2_8
            · exact Or.inl (cyc8 1 3 2 8 9 7 6 5 rfl r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
            · exact Or.inr (cyc9 0 2 8 9 3 7 6 4 5 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e1 G with r0_3|b0_3
        · rcases e4 G with r0_6|b0_6
          · rcases e26 G with r3_5|b3_5
            · exact Or.inl (cyc8 0 3 5 1 8 9 7 6 rfl r0_3 r3_5 (r5_1 G r1_5) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (cyc8 0 4 5 1 8 9 7 6 rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (cyc9 0 2 7 6 5 3 9 8 4 rfl b0_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
          · rcases e38 G with r5_7|b5_7
            · rcases e6 G with r0_8|b0_8
              · rcases e11 G with r1_4|b1_4
                · exact Or.inl (cyc8 0 3 1 4 5 7 9 8 rfl r0_3 (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (cyc9 0 1 4 8 9 3 2 7 6 rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e25 G with r3_4|b3_4
                · exact Or.inl (cyc8 0 1 8 9 7 5 4 3 rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                · exact Or.inr (cyc9 0 2 7 6 5 4 3 9 8 rfl b0_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 2 3 9 8 4 5 7 6 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (cyc9 0 2 7 6 5 4 8 9 3 rfl b0_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
    · exact Or.inr (cyc9 0 1 3 9 8 4 6 7 2 rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))

theorem b89_141 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (b3_9 : G.blue 3 9) (r1_5 : G.red 1 5) (b7_9 : G.blue 7 9) (r0_5 : G.red 0 5) (r0_7 : G.red 0 7) (r3_5 : G.red 3 5) (r1_4 : G.red 1 4) (b2_6 : G.blue 2 6) (r1_7 : G.red 1 7) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e23 G with r2_9|b2_9
  · exact Or.inl (cyc8 0 5 3 2 9 8 1 7 rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_0 G r0_7))
  · rcases e41 G with r5_10|b5_10
    · rcases e48 G with r8_10|b8_10
      · rcases e43 G with r6_9|b6_9
        · exact Or.inl (cyc8 0 1 5 10 8 9 6 7 rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
        · rcases e44 G with r6_10|b6_10
          · exact Or.inl (cyc8 0 5 4 1 8 10 6 7 rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
          · rcases e36 G with r4_10|b4_10
            · rcases e42 G with r6_8|b6_8
              · exact Or.inl (cyc8 0 1 4 5 10 8 6 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
              · rcases e28 G with r3_7|b3_7
                · exact Or.inl (cyc8 0 1 8 10 4 5 3 7 rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                · rcases e2 G with r0_4|b0_4
                  · rcases e22 G with r2_8|b2_8
                    · exact Or.inl (cyc8 0 1 4 10 8 2 3 5 rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e10 G with r1_3|b1_3
                      · rcases e45 G with r7_8|b7_8
                        · exact Or.inl (cyc8 0 1 3 5 4 10 8 7 rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e31 G with r3_10|b3_10
                          · exact Or.inl (cyc8 0 4 5 3 10 8 1 7 rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_1 G r1_8) r1_7 (r7_0 G r0_7))
                          · rcases e40 G with r5_9|b5_9
                            · exact Or.inl (cyc8 0 1 3 5 9 8 10 4 rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                            · exact Or.inr (cyc9 2 3 10 6 4 5 9 7 8 rfl (b2_3 G) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_7 G b7_9) b7_8 (b8_2 G b2_8))
                      · rcases e47 G with r7_10|b7_10
                        · rcases e40 G with r5_9|b5_9
                          · exact Or.inl (cyc8 0 1 4 5 9 8 10 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                          · exact Or.inr (cyc9 0 1 3 7 6 4 5 9 2 rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 3 7 10 6 8 9 2 rfl (b0_1 G) b1_3 b3_7 b7_10 (b10_6 G b6_10) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e47 G with r7_10|b7_10
                    · rcases e29 G with r3_8|b3_8
                      · exact Or.inl (cyc8 0 1 4 5 3 8 10 7 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e40 G with r5_9|b5_9
                        · exact Or.inl (cyc8 0 1 4 5 9 8 10 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                        · exact Or.inr (cyc9 0 2 3 7 6 8 9 5 4 rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · rcases e24 G with r2_10|b2_10
                      · exact Or.inl (cyc8 0 5 3 2 10 4 1 7 rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_1 G r1_4) r1_7 (r7_0 G r0_7))
                      · exact Or.inr (cyc9 0 2 10 7 3 9 8 6 4 rfl b0_2 b2_10 (b10_7 G b7_10) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e6 G with r0_8|b0_8
              · rcases e17 G with r1_10|b1_10
                · rcases e21 G with r2_7|b2_7
                  · exact Or.inl (cyc8 0 1 7 2 3 5 10 8 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e31 G with r3_10|b3_10
                    · exact Or.inl (cyc8 0 7 1 4 5 3 10 8 rfl r0_7 (r7_1 G r1_7) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e10 G with r1_3|b1_3
                        · rcases e42 G with r6_8|b6_8
                          · exact Or.inl (cyc8 0 1 3 5 10 8 6 7 rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e38 G with r5_7|b5_7
                            · rcases e22 G with r2_8|b2_8
                              · exact Or.inl (cyc8 0 1 3 2 8 10 5 4 rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e39 G with r5_8|b5_8
                                  · rcases e24 G with r2_10|b2_10
                                    · exact Or.inl (cyc8 0 1 3 2 10 8 5 4 rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e35 G with r4_9|b4_9
                                      · exact Or.inl (cyc8 0 1 3 5 10 8 9 4 rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                      · rcases e28 G with r3_7|b3_7
                                        · exact Or.inl (cyc8 0 3 7 1 4 5 10 8 rfl r0_3 r3_7 (r7_1 G r1_7) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e13 G with r1_6|b1_6
                                          · exact Or.inl (cyc8 0 3 1 6 7 5 10 8 rfl r0_3 (r3_1 G r1_3) r1_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                          · exact Or.inr (cyc9 0 1 6 4 9 7 3 10 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_7 G b7_9) (b7_3 G b3_7) b3_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (cyc9 2 3 9 7 6 10 4 5 8 rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_2 G b2_8))
                                · exact Or.inr (cyc9 0 2 7 9 8 6 4 10 3 rfl b0_2 b2_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_0 G b0_3))
                            · exact Or.inr (cyc9 2 3 9 8 6 10 4 5 7 rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_2 G b2_7))
                        · exact Or.inr (cyc9 0 1 3 10 4 6 7 9 2 rfl (b0_1 G) b1_3 b3_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                      · rcases e29 G with r3_8|b3_8
                        · rcases e13 G with r1_6|b1_6
                          · exact Or.inl (cyc8 0 5 3 8 10 1 6 7 rfl r0_5 (r5_3 G r3_5) r3_8 r8_10 (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (cyc9 0 1 6 2 7 9 3 10 4 rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_7 b7_9 (b9_3 G b3_9) b3_10 (b10_4 G b4_10) (b4_0 G b0_4))
                        · exact Or.inr (cyc9 0 2 3 8 9 7 6 10 4 rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (cyc9 0 1 10 4 6 7 9 3 2 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · rcases e31 G with r3_10|b3_10
                · rcases e28 G with r3_7|b3_7
                  · exact Or.inl (cyc8 0 5 4 1 8 10 3 7 rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 r8_10 (r10_3 G r3_10) r3_7 (r7_0 G r0_7))
                  · rcases e33 G with r4_7|b4_7
                    · exact Or.inl (cyc8 0 1 8 10 3 5 4 7 rfl (r0_1 G) r1_8 r8_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                    · exact Or.inr (cyc9 0 2 3 7 4 10 6 9 8 rfl b0_2 (b2_3 G) b3_7 (b7_4 G b4_7) b4_10 (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (cyc9 0 2 3 10 4 6 7 9 8 rfl b0_2 (b2_3 G) b3_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e8 G with r0_10|b0_10
        · rcases e31 G with r3_10|b3_10
          · rcases e22 G with r2_8|b2_8
            · exact Or.inl (cyc8 0 5 4 1 8 2 3 10 rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
            · rcases e27 G with r3_6|b3_6
              · exact Or.inl (cyc8 0 1 4 5 10 3 6 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e36 G with r4_10|b4_10
                · rcases e21 G with r2_7|b2_7
                  · exact Or.inl (cyc8 0 1 4 5 10 3 2 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                  · rcases e39 G with r5_8|b5_8
                    · rcases e42 G with r6_8|b6_8
                      · exact Or.inl (cyc8 0 1 4 10 5 8 6 7 rfl (r0_1 G) r1_4 r4_10 (r10_5 G r5_10) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (cyc8 0 4 10 3 5 8 1 7 rfl r0_4 r4_10 (r10_3 G r3_10) r3_5 r5_8 (r8_1 G r1_8) r1_7 (r7_0 G r0_7))
                        · rcases e47 G with r7_10|b7_10
                          · rcases e10 G with r1_3|b1_3
                            · rcases e29 G with r3_8|b3_8
                              · exact Or.inl (cyc8 0 1 3 8 5 4 10 7 rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_0 G r0_7))
                              · rcases e16 G with r1_9|b1_9
                                · exact Or.inl (cyc8 0 1 9 8 5 3 10 7 rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · exact Or.inr (cyc9 0 1 9 3 8 2 7 6 4 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_8 (b8_2 G b2_8) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (cyc9 0 1 3 2 7 9 8 6 4 rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
                          · exact Or.inr (cyc9 0 2 3 9 7 10 8 6 4 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) b7_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
                    · rcases e49 G with r9_10|b9_10
                      · exact Or.inl (cyc8 0 5 3 10 9 8 1 7 rfl r0_5 (r5_3 G r3_5) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8) r1_7 (r7_0 G r0_7))
                      · exact Or.inr (cyc9 2 3 6 4 5 8 10 9 7 rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_9 G b9_10) (b9_7 G b7_9) (b7_2 G b2_7))
                · rcases e47 G with r7_10|b7_10
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (cyc8 0 7 10 3 5 4 1 8 rfl r0_7 r7_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_0 G r0_8))
                    · exact Or.inr (cyc9 0 2 3 9 7 6 4 10 8 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                  · rcases e29 G with r3_8|b3_8
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (cyc8 0 4 5 10 3 8 1 7 rfl r0_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_1 G r1_8) r1_7 (r7_0 G r0_7))
                      · exact Or.inr (cyc9 0 2 3 6 7 9 8 10 4 rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_0 G b0_4))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e40 G with r5_9|b5_9
                        · exact Or.inl (cyc8 0 4 1 8 9 5 3 10 rfl r0_4 (r4_1 G r1_4) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_10 (r10_0 G r0_10))
                        · exact Or.inr (cyc9 2 3 6 4 5 9 7 10 8 rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_7 G b7_9) b7_10 (b10_8 G b8_10) (b8_2 G b2_8))
                      · exact Or.inr (cyc9 0 2 3 6 7 9 8 10 4 rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_0 G b0_4))
          · rcases e2 G with r0_4|b0_4
            · rcases e39 G with r5_8|b5_8
              · rcases e43 G with r6_9|b6_9
                · exact Or.inl (cyc8 0 1 4 5 8 9 6 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                · rcases e17 G with r1_10|b1_10
                  · rcases e42 G with r6_8|b6_8
                    · exact Or.inl (cyc8 0 4 1 7 6 8 5 10 rfl r0_4 (r4_1 G r1_4) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
                    · rcases e21 G with r2_7|b2_7
                      · exact Or.inl (cyc8 0 4 1 7 2 3 5 10 rfl r0_4 (r4_1 G r1_4) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_10 (r10_0 G r0_10))
                      · rcases e36 G with r4_10|b4_10
                        · rcases e10 G with r1_3|b1_3
                          · rcases e27 G with r3_6|b3_6
                            · exact Or.inl (cyc8 0 1 4 10 5 3 6 7 rfl (r0_1 G) r1_4 r4_10 (r10_5 G r5_10) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e38 G with r5_7|b5_7
                              · rcases e24 G with r2_10|b2_10
                                · exact Or.inl (cyc8 0 1 3 2 10 4 5 7 rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                                · rcases e35 G with r4_9|b4_9
                                  · exact Or.inl (cyc8 0 1 3 5 8 9 4 10 rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_0 G r0_10))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e22 G with r2_8|b2_8
                                      · exact Or.inl (cyc8 0 1 3 2 8 5 4 10 rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_0 G r0_10))
                                      · rcases e28 G with r3_7|b3_7
                                        · exact Or.inl (cyc8 0 4 10 1 3 7 5 8 rfl r0_4 r4_10 (r10_1 G r1_10) r1_3 r3_7 (r7_5 G r5_7) r5_8 (r8_0 G r0_8))
                                        · rcases e16 G with r1_9|b1_9
                                          · exact Or.inl (cyc8 0 4 10 1 9 8 5 7 rfl r0_4 r4_10 (r10_1 G r1_10) r1_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_0 G r0_7))
                                          · exact Or.inr (cyc9 0 1 9 3 7 6 8 10 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_7 (b7_6 G) b6_8 b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                    · exact Or.inr (cyc9 0 2 7 6 4 9 3 10 8 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
                              · exact Or.inr (cyc9 2 3 10 8 6 4 5 7 9 rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_2 G b2_9))
                          · exact Or.inr (cyc9 0 1 3 10 8 6 7 9 2 rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                        · rcases e33 G with r4_7|b4_7
                          · rcases e6 G with r0_8|b0_8
                            · rcases e10 G with r1_3|b1_3
                              · rcases e27 G with r3_6|b3_6
                                · exact Or.inl (cyc8 0 1 3 6 7 4 5 8 rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_0 G r0_8))
                                · rcases e19 G with r2_5|b2_5
                                  · exact Or.inl (cyc8 0 4 7 1 3 2 5 8 rfl r0_4 r4_7 (r7_1 G r1_7) r1_3 (r3_2 G) r2_5 r5_8 (r8_0 G r0_8))
                                  · exact Or.inr (cyc9 2 3 6 7 9 8 10 4 5 rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                              · exact Or.inr (cyc9 0 1 3 9 8 10 4 6 2 rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                            · exact Or.inr (cyc9 0 2 3 9 7 6 4 10 8 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e10 G with r1_3|b1_3
                              · rcases e37 G with r5_6|b5_6
                                · rcases e16 G with r1_9|b1_9
                                  · exact Or.inl (cyc8 0 4 1 9 8 5 6 7 rfl r0_4 (r4_1 G r1_4) r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (cyc9 0 1 9 3 10 4 6 7 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                · exact Or.inr (cyc9 2 3 9 8 10 4 5 6 7 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
                              · exact Or.inr (cyc9 0 1 3 9 8 6 4 7 2 rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_7 (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (cyc9 0 2 3 9 6 7 4 10 8 rfl b0_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                  · rcases e25 G with r3_4|b3_4
                    · rcases e34 G with r4_8|b4_8
                      · exact Or.inl (cyc8 0 7 1 8 4 3 5 10 rfl r0_7 (r7_1 G r1_7) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) r3_5 r5_10 (r10_0 G r0_10))
                      · exact Or.inr (cyc9 0 1 10 3 9 8 4 6 2 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 10 3 4 6 7 9 2 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_4 b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (cyc9 2 3 10 8 5 4 6 7 9 rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9))
            · exact Or.inr (cyc9 0 2 3 10 8 9 7 6 4 rfl b0_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
        · rcases e34 G with r4_8|b4_8
          · rcases e25 G with r3_4|b3_4
            · rcases e39 G with r5_8|b5_8
              · rcases e27 G with r3_6|b3_6
                · exact Or.inl (cyc8 0 1 4 8 5 3 6 7 rfl (r0_1 G) r1_4 r4_8 (r8_5 G r5_8) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e21 G with r2_7|b2_7
                  · exact Or.inl (cyc8 0 1 4 8 5 3 2 7 rfl (r0_1 G) r1_4 r4_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                  · rcases e36 G with r4_10|b4_10
                    · rcases e44 G with r6_10|b6_10
                      · exact Or.inl (cyc8 0 1 4 3 5 10 6 7 rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e10 G with r1_3|b1_3
                        · rcases e2 G with r0_4|b0_4
                          · rcases e47 G with r7_10|b7_10
                            · exact Or.inl (cyc8 0 1 3 4 8 5 10 7 rfl (r0_1 G) r1_3 r3_4 r4_8 (r8_5 G r5_8) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e40 G with r5_9|b5_9
                              · exact Or.inl (cyc8 0 4 3 5 9 8 1 7 rfl r0_4 (r4_3 G r3_4) r3_5 r5_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 2 3 6 4 5 9 7 10 rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_7 G b7_9) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 4 6 3 2 7 9 8 10 rfl b0_4 b4_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (cyc9 0 1 3 2 6 7 9 8 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e13 G with r1_6|b1_6
                        · exact Or.inl (cyc8 0 3 4 5 8 1 6 7 rfl r0_3 r3_4 (r4_5 G) r5_8 (r8_1 G r1_8) r1_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (cyc9 0 1 6 3 2 7 9 8 10 rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 2 7 6 4 10 8 9 3 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
              · exact Or.inr (cyc9 0 2 9 7 6 4 5 8 10 rfl b0_2 b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
            · exact Or.inr (cyc9 0 2 3 4 6 7 9 8 10 rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · exact Or.inr (cyc9 0 2 3 9 7 6 4 8 10 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_8 b8_10 (b10_0 G b0_10))
    · rcases e48 G with r8_10|b8_10
      · rcases e8 G with r0_10|b0_10
        · rcases e31 G with r3_10|b3_10
          · rcases e17 G with r1_10|b1_10
            · rcases e27 G with r3_6|b3_6
              · exact Or.inl (cyc8 0 5 1 8 10 3 6 7 rfl r0_5 (r5_1 G r1_5) r1_8 r8_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e21 G with r2_7|b2_7
                · exact Or.inl (cyc8 0 5 1 8 10 3 2 7 rfl r0_5 (r5_1 G r1_5) r1_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                · rcases e34 G with r4_8|b4_8
                  · exact Or.inl (cyc8 0 5 3 10 8 4 1 7 rfl r0_5 (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_1 G r1_4) r1_7 (r7_0 G r0_7))
                  · rcases e47 G with r7_10|b7_10
                    · rcases e24 G with r2_10|b2_10
                      · exact Or.inl (cyc8 0 1 4 5 3 2 10 7 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_0 G r0_7))
                      · exact Or.inr (cyc9 2 3 6 7 9 8 4 5 10 rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_2 G b2_10))
                    · exact Or.inr (cyc9 2 3 6 7 10 5 4 8 9 rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (cyc9 0 1 10 5 4 6 7 9 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
          · rcases e34 G with r4_8|b4_8
            · rcases e17 G with r1_10|b1_10
              · rcases e22 G with r2_8|b2_8
                · exact Or.inl (cyc8 0 1 4 5 3 2 8 10 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                · exact Or.inr (cyc9 2 3 10 5 4 6 7 9 8 rfl (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (cyc9 0 1 10 5 4 6 7 9 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (cyc9 2 3 10 5 4 8 9 7 6 rfl (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
        · exact Or.inr (cyc9 0 2 3 9 7 6 4 5 10 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
      · rcases e29 G with r3_8|b3_8
        · rcases e2 G with r0_4|b0_4
          · rcases e28 G with r3_7|b3_7
            · rcases e35 G with r4_9|b4_9
              · exact Or.inl (cyc8 0 1 5 4 9 8 3 7 rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_0 G r0_7))
              · rcases e6 G with r0_8|b0_8
                · rcases e17 G with r1_10|b1_10
                  · rcases e8 G with r0_10|b0_10
                    · rcases e24 G with r2_10|b2_10
                      · exact Or.inl (cyc8 0 4 5 1 7 3 2 10 rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                      · rcases e13 G with r1_6|b1_6
                        · exact Or.inl (cyc8 0 4 5 1 6 7 3 8 rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_0 G r0_8))
                        · exact Or.inr (cyc9 0 1 6 4 5 10 8 9 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 2 3 9 7 6 4 5 10 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 1 10 5 4 6 7 9 2 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 2 6 7 9 4 5 10 8 rfl b0_2 b2_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_0 G b0_8))
            · exact Or.inr (cyc9 2 3 7 6 4 5 10 8 9 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
          · exact Or.inr (cyc9 0 2 6 7 9 8 10 5 4 rfl b0_2 b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (cyc9 2 3 8 10 5 4 6 7 9 rfl (b2_3 G) b3_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9))

theorem b89_142 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (b3_9 : G.blue 3 9) (r1_5 : G.red 1 5) (b7_9 : G.blue 7 9) (r0_5 : G.red 0 5) (b0_7 : G.blue 0 7) (r5_8 : G.red 5 8) (r3_4 : G.red 3 4) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e13 G with r1_6|b1_6
  · rcases e21 G with r2_7|b2_7
    · exact Or.inl (cyc8 0 1 6 7 2 3 4 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
    · rcases e42 G with r6_8|b6_8
      · rcases e26 G with r3_5|b3_5
        · rcases e23 G with r2_9|b2_9
          · exact Or.inl (cyc8 0 1 6 8 9 2 3 5 rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
          · rcases e36 G with r4_10|b4_10
            · rcases e47 G with r7_10|b7_10
              · exact Or.inl (cyc8 0 1 6 7 10 4 3 5 rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_3 G r3_4) r3_5 (r5_0 G r0_5))
              · rcases e41 G with r5_10|b5_10
                · rcases e44 G with r6_10|b6_10
                  · exact Or.inl (cyc8 0 1 8 6 10 4 3 5 rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_4 G r4_10) (r4_3 G r3_4) r3_5 (r5_0 G r0_5))
                  · rcases e34 G with r4_8|b4_8
                    · rcases e28 G with r3_7|b3_7
                      · exact Or.inl (cyc8 0 1 6 7 3 4 8 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_8 (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e17 G with r1_10|b1_10
                        · rcases e20 G with r2_6|b2_6
                          · exact Or.inl (cyc8 0 1 6 2 3 4 8 5 rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_8 (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e40 G with r5_9|b5_9
                            · exact Or.inl (cyc8 1 6 8 9 5 3 4 10 rfl r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_4 r4_10 (r10_1 G r1_10))
                            · exact Or.inr (cyc9 0 2 3 9 5 4 6 10 7 rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_7 G b7_10) (b7_0 G b0_7))
                        · rcases e35 G with r4_9|b4_9
                          · exact Or.inl (cyc8 0 1 6 8 9 4 3 5 rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_5 (r5_0 G r0_5))
                          · exact Or.inr (cyc9 0 1 10 6 4 9 2 3 7 rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (cyc9 0 2 3 9 8 4 6 10 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 b6_10 (b10_7 G b7_10) (b7_0 G b0_7))
                · rcases e48 G with r8_10|b8_10
                  · exact Or.inl (cyc8 0 1 6 8 10 4 3 5 rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_4 G r4_10) (r4_3 G r3_4) r3_5 (r5_0 G r0_5))
                  · exact Or.inr (cyc9 0 2 9 8 10 5 4 6 7 rfl b0_2 b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e31 G with r3_10|b3_10
              · rcases e48 G with r8_10|b8_10
                · exact Or.inl (cyc8 0 1 6 8 10 3 4 5 rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (cyc9 0 2 3 9 8 10 4 6 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e22 G with r2_8|b2_8
                · exact Or.inl (cyc8 0 1 6 8 2 3 4 5 rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (cyc9 0 2 8 9 3 10 4 6 7 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e22 G with r2_8|b2_8
          · exact Or.inl (cyc8 0 1 6 8 2 3 4 5 rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (cyc9 0 2 8 9 3 5 4 6 7 rfl b0_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e31 G with r3_10|b3_10
        · rcases e36 G with r4_10|b4_10
          · rcases e26 G with r3_5|b3_5
            · rcases e11 G with r1_4|b1_4
              · rcases e49 G with r9_10|b9_10
                · exact Or.inl (cyc8 0 1 4 3 10 9 8 5 rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                · rcases e41 G with r5_10|b5_10
                  · rcases e23 G with r2_9|b2_9
                    · exact Or.inl (cyc8 0 1 4 3 2 9 8 5 rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e47 G with r7_10|b7_10
                      · exact Or.inl (cyc8 0 1 6 7 10 3 4 5 rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e20 G with r2_6|b2_6
                          · exact Or.inl (cyc8 0 1 6 2 3 4 10 5 rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e48 G with r8_10|b8_10
                            · rcases e28 G with r3_7|b3_7
                              · exact Or.inl (cyc8 0 1 6 7 3 4 10 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                              · rcases e19 G with r2_5|b2_5
                                · exact Or.inl (cyc8 0 1 8 5 2 3 10 4 rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                · exact Or.inr (cyc9 0 2 5 4 6 8 9 3 7 rfl b0_2 b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_0 G b0_7))
                            · rcases e38 G with r5_7|b5_7
                              · exact Or.inl (cyc8 0 1 6 7 5 3 10 4 rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                              · exact Or.inr (cyc9 0 2 3 9 8 6 4 5 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                        · rcases e48 G with r8_10|b8_10
                          · rcases e29 G with r3_8|b3_8
                            · rcases e20 G with r2_6|b2_6
                              · exact Or.inl (cyc8 0 1 6 2 3 4 10 5 rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                              · rcases e38 G with r5_7|b5_7
                                · exact Or.inl (cyc8 1 4 3 8 10 5 7 6 rfl r1_4 (r4_3 G r3_4) r3_8 r8_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_1 G r1_6))
                                · exact Or.inr (cyc9 0 2 3 9 8 6 4 5 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                            · exact Or.inr (cyc9 0 2 3 8 9 10 7 6 4 rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · exact Or.inr (cyc9 0 2 3 9 7 10 8 6 4 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) b7_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (cyc9 0 2 3 9 10 5 4 6 7 rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (cyc9 0 1 4 6 8 9 3 2 7 rfl (b0_1 G) b1_4 b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
            · exact Or.inr (cyc9 0 2 3 5 4 6 8 9 7 rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
          · rcases e8 G with r0_10|b0_10
            · rcases e48 G with r8_10|b8_10
              · rcases e11 G with r1_4|b1_4
                · rcases e24 G with r2_10|b2_10
                  · exact Or.inl (cyc8 0 1 4 3 2 10 8 5 rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                  · rcases e16 G with r1_9|b1_9
                    · exact Or.inl (cyc8 0 1 9 8 5 4 3 10 rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (cyc9 0 1 9 3 2 10 4 6 7 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (cyc9 0 1 4 6 8 9 3 2 7 rfl (b0_1 G) b1_4 b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
              · exact Or.inr (cyc9 0 2 3 9 8 10 4 6 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (cyc9 0 7 2 3 9 8 6 4 10 rfl b0_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
        · rcases e36 G with r4_10|b4_10
          · rcases e8 G with r0_10|b0_10
            · rcases e19 G with r2_5|b2_5
              · exact Or.inl (cyc8 0 1 8 5 2 3 4 10 rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
              · rcases e47 G with r7_10|b7_10
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (cyc8 0 1 6 7 10 4 5 8 rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                  · exact Or.inr (cyc9 0 7 6 4 5 2 3 9 8 rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (cyc9 2 3 10 7 9 8 6 4 5 rfl (b2_3 G) b3_10 (b10_7 G b7_10) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
            · rcases e41 G with r5_10|b5_10
              · rcases e22 G with r2_8|b2_8
                · exact Or.inl (cyc8 0 1 8 2 3 4 10 5 rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                · rcases e11 G with r1_4|b1_4
                  · rcases e49 G with r9_10|b9_10
                    · rcases e26 G with r3_5|b3_5
                      · exact Or.inl (cyc8 0 1 8 9 10 4 3 5 rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_3 G r3_4) r3_5 (r5_0 G r0_5))
                      · exact Or.inr (cyc9 0 2 3 5 4 6 8 9 7 rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                    · rcases e26 G with r3_5|b3_5
                      · rcases e2 G with r0_4|b0_4
                        · rcases e33 G with r4_7|b4_7
                          · rcases e40 G with r5_9|b5_9
                            · exact Or.inl (cyc8 0 4 7 6 1 8 9 5 rfl r0_4 r4_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · exact Or.inr (cyc9 0 2 3 10 9 5 4 6 7 rfl b0_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (cyc9 0 2 3 10 9 8 6 4 7 rfl b0_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_7 (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 4 6 7 2 8 9 3 10 rfl b0_4 b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 2 3 5 4 6 7 9 10 rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 1 4 6 8 2 3 9 7 rfl (b0_1 G) b1_4 b4_6 b6_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_0 G b0_7))
              · exact Or.inr (cyc9 0 2 3 9 7 6 4 5 10 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
          · exact Or.inr (cyc9 0 2 3 10 4 6 8 9 7 rfl b0_2 (b2_3 G) b3_10 (b10_4 G b4_10) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
  · rcases e24 G with r2_10|b2_10
    · rcases e48 G with r8_10|b8_10
      · exact Or.inl (cyc8 0 1 8 10 2 3 4 5 rfl (r0_1 G) r1_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (cyc8 0 1 8 5 4 3 2 10 rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
        · rcases e49 G with r9_10|b9_10
          · exact Or.inl (cyc8 1 5 4 3 2 10 9 8 rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
          · rcases e41 G with r5_10|b5_10
            · rcases e34 G with r4_8|b4_8
              · exact Or.inl (cyc8 0 1 8 4 3 2 10 5 rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
              · exact Or.inr (cyc9 0 1 6 4 8 10 9 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 b8_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (cyc9 0 1 6 4 5 10 8 9 7 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
    · rcases e36 G with r4_10|b4_10
      · rcases e49 G with r9_10|b9_10
        · rcases e19 G with r2_5|b2_5
          · exact Or.inl (cyc8 1 5 2 3 4 10 9 8 rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
          · exact Or.inr (cyc9 0 1 6 4 5 2 3 9 7 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_0 G b0_7))
        · rcases e41 G with r5_10|b5_10
          · rcases e22 G with r2_8|b2_8
            · exact Or.inl (cyc8 0 1 8 2 3 4 10 5 rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
            · rcases e26 G with r3_5|b3_5
              · rcases e34 G with r4_8|b4_8
                · rcases e47 G with r7_10|b7_10
                  · rcases e17 G with r1_10|b1_10
                    · rcases e19 G with r2_5|b2_5
                      · rcases e28 G with r3_7|b3_7
                        · exact Or.inl (cyc8 0 1 8 4 3 7 10 5 rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) r3_7 r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e42 G with r6_8|b6_8
                          · exact Or.inl (cyc8 0 1 8 6 7 10 4 5 rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (cyc9 0 1 6 8 2 10 9 3 7 rfl (b0_1 G) b1_6 b6_8 (b8_2 G b2_8) b2_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (cyc9 0 1 6 4 5 2 3 9 7 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_0 G b0_7))
                    · rcases e42 G with r6_8|b6_8
                      · exact Or.inl (cyc8 0 1 8 6 7 10 4 5 rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (cyc9 0 1 10 2 3 9 8 6 7 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e44 G with r6_10|b6_10
                    · rcases e27 G with r3_6|b3_6
                      · exact Or.inl (cyc8 0 1 8 4 3 6 10 5 rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) r3_6 r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
                      · exact Or.inr (cyc9 0 1 6 3 2 8 9 10 7 rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_0 G b0_7))
                    · rcases e11 G with r1_4|b1_4
                      · rcases e45 G with r7_8|b7_8
                        · rcases e28 G with r3_7|b3_7
                          · exact Or.inl (cyc8 0 1 8 7 3 4 10 5 rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) r3_4 r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                          · exact Or.inr (cyc9 0 1 6 10 2 8 9 3 7 rfl (b0_1 G) b1_6 b6_10 (b10_2 G b2_10) b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 1 6 10 2 3 9 8 7 rfl (b0_1 G) b1_6 b6_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (cyc9 0 1 4 6 7 10 9 3 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 6 4 8 2 3 9 7 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_0 G b0_7))
              · exact Or.inr (cyc9 0 1 6 4 5 3 9 8 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 1 6 4 5 10 9 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (cyc9 0 1 6 4 10 2 3 9 7 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_0 G b0_7))

theorem b89_143 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (b3_9 : G.blue 3 9) (r1_5 : G.red 1 5) (b7_9 : G.blue 7 9) (r0_5 : G.red 0 5) (b0_7 : G.blue 0 7) (r5_8 : G.red 5 8) (b3_4 : G.blue 3 4) (r1_6 : G.red 1 6) (r2_8 : G.red 2 8) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e24 G with r2_10|b2_10
  · rcases e44 G with r6_10|b6_10
    · rcases e36 G with r4_10|b4_10
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (cyc8 0 1 8 5 4 10 2 3 rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
        · rcases e19 G with r2_5|b2_5
          · rcases e33 G with r4_7|b4_7
            · exact Or.inl (cyc8 0 1 6 7 4 10 2 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
            · rcases e42 G with r6_8|b6_8
              · exact Or.inl (cyc8 0 1 6 8 2 10 4 5 rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e14 G with r1_7|b1_7
                · exact Or.inl (cyc8 0 1 7 6 10 2 8 5 rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                · exact Or.inr (cyc9 0 1 7 4 6 8 9 3 2 rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e42 G with r6_8|b6_8
            · exact Or.inl (cyc8 0 1 6 8 2 10 4 5 rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (cyc9 0 2 5 4 3 9 8 6 7 rfl b0_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · rcases e48 G with r8_10|b8_10
        · rcases e17 G with r1_10|b1_10
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (cyc8 0 3 2 8 10 6 1 5 rfl r0_3 (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_1 G r1_6) r1_5 (r5_0 G r0_5))
            · rcases e19 G with r2_5|b2_5
              · rcases e33 G with r4_7|b4_7
                · exact Or.inl (cyc8 0 1 8 10 6 7 4 5 rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                · rcases e28 G with r3_7|b3_7
                  · exact Or.inl (cyc8 0 1 6 7 3 2 8 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                  · rcases e42 G with r6_8|b6_8
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (cyc8 0 1 5 2 10 6 8 9 rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e49 G with r9_10|b9_10
                        · exact Or.inl (cyc8 0 1 6 8 9 10 2 5 rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
                        · rcases e20 G with r2_6|b2_6
                          · rcases e41 G with r5_10|b5_10
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (cyc8 0 1 6 2 8 10 5 4 rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e14 G with r1_7|b1_7
                                · exact Or.inl (cyc8 0 1 7 6 2 8 10 5 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                · exact Or.inr (cyc9 0 1 7 6 4 10 9 3 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (cyc9 0 2 3 7 6 4 5 10 9 rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_0 G b0_9))
                          · rcases e26 G with r3_5|b3_5
                            · exact Or.inl (cyc8 0 1 6 8 10 2 3 5 rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
                            · exact Or.inr (cyc9 0 2 6 7 3 5 4 10 9 rfl b0_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_0 G b0_9))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e16 G with r1_9|b1_9
                        · exact Or.inl (cyc8 0 5 2 8 9 1 6 10 rfl r0_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_1 G r1_9) r1_6 r6_10 (r10_0 G r0_10))
                        · exact Or.inr (cyc9 0 1 9 8 6 4 7 3 2 rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 2 3 7 9 8 6 4 10 rfl b0_2 (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
              · rcases e6 G with r0_8|b0_8
                · rcases e41 G with r5_10|b5_10
                  · rcases e27 G with r3_6|b3_6
                    · exact Or.inl (cyc8 0 1 5 10 6 3 2 8 rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                    · rcases e16 G with r1_9|b1_9
                      · rcases e21 G with r2_7|b2_7
                        · exact Or.inl (cyc8 0 1 5 10 6 7 2 8 rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_8 (r8_0 G r0_8))
                        · rcases e49 G with r9_10|b9_10
                          · rcases e42 G with r6_8|b6_8
                            · rcases e18 G with r2_4|b2_4
                              · exact Or.inl (cyc8 0 1 5 4 2 10 6 8 rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
                              · rcases e26 G with r3_5|b3_5
                                · exact Or.inl (cyc8 0 1 5 3 2 10 6 8 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
                                · rcases e34 G with r4_8|b4_8
                                  · exact Or.inl (cyc8 0 1 6 10 2 8 4 5 rfl (r0_1 G) r1_6 r6_10 (r10_2 G r2_10) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (cyc9 0 2 5 3 6 4 8 9 7 rfl b0_2 b2_5 (b5_3 G b3_5) b3_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                            · exact Or.inr (cyc9 0 2 5 4 3 6 8 9 7 rfl b0_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                          · exact Or.inr (cyc9 0 2 5 4 10 9 3 6 7 rfl b0_2 b2_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (cyc9 0 1 9 3 2 5 4 6 7 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 0 2 5 10 4 6 7 9 3 rfl b0_2 b2_5 b5_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_0 G b0_3))
                · exact Or.inr (cyc9 0 3 2 5 4 6 7 9 8 rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (cyc9 0 1 10 4 6 7 9 3 2 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (cyc9 0 2 3 9 8 10 4 6 7 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e49 G with r9_10|b9_10
      · rcases e41 G with r5_10|b5_10
        · rcases e17 G with r1_10|b1_10
          · rcases e28 G with r3_7|b3_7
            · exact Or.inl (cyc8 0 1 6 7 3 2 8 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
            · rcases e43 G with r6_9|b6_9
              · exact Or.inl (cyc8 0 1 6 9 8 2 10 5 rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
              · rcases e19 G with r2_5|b2_5
                · rcases e47 G with r7_10|b7_10
                  · exact Or.inl (cyc8 0 1 6 7 10 2 8 5 rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                  · rcases e34 G with r4_8|b4_8
                    · rcases e11 G with r1_4|b1_4
                      · exact Or.inl (cyc8 0 1 4 8 9 10 2 5 rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
                      · exact Or.inr (cyc9 0 1 4 6 10 7 9 3 2 rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_7 G b7_10) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 2 3 4 8 9 6 10 7 rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_7 G b7_10) (b7_0 G b0_7))
                · rcases e10 G with r1_3|b1_3
                  · exact Or.inl (cyc8 0 1 3 2 8 9 10 5 rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_0 G r0_5))
                  · exact Or.inr (cyc9 0 1 3 2 5 4 6 9 7 rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_7 G b7_9) (b7_0 G b0_7))
          · rcases e18 G with r2_4|b2_4
            · exact Or.inl (cyc8 0 1 8 9 10 2 4 5 rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (cyc9 0 1 10 6 4 2 3 9 7 rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_0 G b0_7))
        · rcases e8 G with r0_10|b0_10
          · rcases e16 G with r1_9|b1_9
            · rcases e48 G with r8_10|b8_10
              · rcases e18 G with r2_4|b2_4
                · exact Or.inl (cyc8 0 1 5 4 2 8 9 10 rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                · rcases e40 G with r5_9|b5_9
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (cyc8 0 1 5 8 9 10 2 3 rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (cyc9 0 2 4 5 10 6 7 9 3 rfl b0_2 b2_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_0 G b0_3))
                  · exact Or.inr (cyc9 0 2 3 4 6 10 5 9 7 rfl b0_2 (b2_3 G) b3_4 b4_6 b6_10 (b10_5 G b5_10) b5_9 (b9_7 G b7_9) (b7_0 G b0_7))
              · exact Or.inr (cyc9 0 2 3 4 5 10 8 9 7 rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
            · exact Or.inr (cyc9 0 1 9 3 4 5 10 6 7 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (cyc9 0 2 3 9 7 6 4 5 10 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
      · rcases e36 G with r4_10|b4_10
        · rcases e38 G with r5_7|b5_7
          · exact Or.inl (cyc8 1 6 7 5 4 10 2 8 rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_2 G r2_10) r2_8 (r8_1 G r1_8))
          · exact Or.inr (cyc9 0 2 3 9 10 6 4 5 7 rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
        · rcases e47 G with r7_10|b7_10
          · exact Or.inl (cyc8 0 1 6 7 10 2 8 5 rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
          · rcases e19 G with r2_5|b2_5
            · rcases e27 G with r3_6|b3_6
              · rcases e45 G with r7_8|b7_8
                · exact Or.inl (cyc8 0 1 8 7 6 3 2 5 rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_0 G r0_5))
                · exact Or.inr (cyc9 0 2 3 4 6 10 9 8 7 rfl b0_2 (b2_3 G) b3_4 b4_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
              · rcases e6 G with r0_8|b0_8
                · rcases e16 G with r1_9|b1_9
                  · rcases e17 G with r1_10|b1_10
                    · rcases e45 G with r7_8|b7_8
                      · exact Or.inl (cyc8 0 5 2 10 1 6 7 8 rfl r0_5 (r5_2 G r2_5) r2_10 (r10_1 G r1_10) r1_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                      · exact Or.inr (cyc9 0 2 3 4 6 10 9 8 7 rfl b0_2 (b2_3 G) b3_4 b4_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                    · exact Or.inr (cyc9 0 1 10 4 6 7 9 3 2 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 9 7 6 10 4 3 2 rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 2 3 4 6 7 10 9 8 rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 2 5 4 3 9 10 6 7 rfl b0_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
  · rcases e31 G with r3_10|b3_10
    · rcases e44 G with r6_10|b6_10
      · exact Or.inl (cyc8 0 1 6 10 3 2 8 5 rfl (r0_1 G) r1_6 r6_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
      · rcases e8 G with r0_10|b0_10
        · rcases e11 G with r1_4|b1_4
          · exact Or.inl (cyc8 0 1 4 5 8 2 3 10 rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
          · exact Or.inr (cyc9 0 1 4 3 9 7 6 10 2 rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
        · rcases e36 G with r4_10|b4_10
          · exact Or.inl (cyc8 0 1 8 2 3 10 4 5 rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
          · rcases e40 G with r5_9|b5_9
            · rcases e49 G with r9_10|b9_10
              · exact Or.inl (cyc8 0 1 8 2 3 10 9 5 rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e28 G with r3_7|b3_7
                · exact Or.inl (cyc8 0 1 6 7 3 2 8 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                · rcases e42 G with r6_8|b6_8
                  · rcases e16 G with r1_9|b1_9
                    · rcases e41 G with r5_10|b5_10
                      · exact Or.inl (cyc8 0 1 6 8 2 3 10 5 rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_0 G r0_5))
                      · exact Or.inr (cyc9 0 2 3 9 7 6 4 5 10 rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                    · exact Or.inr (cyc9 0 1 9 3 2 10 4 6 7 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 0 2 3 4 10 6 8 9 7 rfl b0_2 (b2_3 G) b3_4 b4_10 (b10_6 G b6_10) b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
            · exact Or.inr (cyc9 0 2 3 4 5 9 7 6 10 rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
    · rcases e40 G with r5_9|b5_9
      · rcases e43 G with r6_9|b6_9
        · rcases e34 G with r4_8|b4_8
          · rcases e11 G with r1_4|b1_4
            · rcases e21 G with r2_7|b2_7
              · exact Or.inl (cyc8 0 1 6 7 2 8 4 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
              · rcases e6 G with r0_8|b0_8
                · rcases e27 G with r3_6|b3_6
                  · exact Or.inl (cyc8 0 1 5 9 6 3 2 8 rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                  · rcases e33 G with r4_7|b4_7
                    · exact Or.inl (cyc8 0 1 4 7 6 9 5 8 rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e20 G with r2_6|b2_6
                        · exact Or.inl (cyc8 0 1 4 5 8 2 6 9 rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) r2_6 r6_9 (r9_0 G r0_9))
                        · rcases e48 G with r8_10|b8_10
                          · rcases e41 G with r5_10|b5_10
                            · exact Or.inl (cyc8 0 5 10 8 4 1 6 9 rfl r0_5 r5_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_1 G r1_4) r1_6 r6_9 (r9_0 G r0_9))
                            · exact Or.inr (cyc9 0 2 6 4 5 10 3 9 7 rfl b0_2 b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) b3_9 (b9_7 G b7_9) (b7_0 G b0_7))
                          · exact Or.inr (cyc9 0 2 6 4 3 10 8 9 7 rfl b0_2 b2_6 (b6_4 G b4_6) (b4_3 G b3_4) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                      · rcases e26 G with r3_5|b3_5
                        · exact Or.inl (cyc8 0 1 6 9 5 3 2 8 rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · exact Or.inr (cyc9 0 2 10 3 5 4 6 7 9 rfl b0_2 b2_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                · exact Or.inr (cyc9 0 2 10 3 4 6 7 9 8 rfl b0_2 b2_10 (b10_3 G b3_10) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 1 4 6 7 9 3 10 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) b3_10 (b10_2 G b2_10) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 2 10 3 9 8 4 6 7 rfl b0_2 b2_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e33 G with r4_7|b4_7
          · rcases e34 G with r4_8|b4_8
            · exact Or.inl (cyc8 0 1 6 7 4 8 9 5 rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · exact Or.inr (cyc9 0 2 10 3 4 8 9 6 7 rfl b0_2 b2_10 (b10_3 G b3_10) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · rcases e48 G with r8_10|b8_10
            · rcases e47 G with r7_10|b7_10
              · exact Or.inl (cyc8 0 1 6 7 10 8 9 5 rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e6 G with r0_8|b0_8
                · rcases e16 G with r1_9|b1_9
                  · rcases e4 G with r0_6|b0_6
                    · rcases e10 G with r1_3|b1_3
                      · exact Or.inl (cyc8 0 5 9 8 2 3 1 6 rfl r0_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_1 G r1_3) r1_6 (r6_0 G r0_6))
                      · exact Or.inr (cyc9 0 1 3 4 6 9 7 10 2 rfl (b0_1 G) b1_3 b3_4 b4_6 b6_9 (b9_7 G b7_9) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e41 G with r5_10|b5_10
                      · rcases e44 G with r6_10|b6_10
                        · rcases e26 G with r3_5|b3_5
                          · exact Or.inl (cyc8 0 1 6 10 5 3 2 8 rfl (r0_1 G) r1_6 r6_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                          · exact Or.inr (cyc9 0 2 10 3 5 4 6 9 7 rfl b0_2 b2_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 b6_9 (b9_7 G b7_9) (b7_0 G b0_7))
                        · rcases e11 G with r1_4|b1_4
                          · rcases e18 G with r2_4|b2_4
                            · rcases e29 G with r3_8|b3_8
                              · exact Or.inl (cyc8 0 1 4 2 3 8 9 5 rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · exact Or.inr (cyc9 0 2 10 3 8 9 6 4 7 rfl b0_2 b2_10 (b10_3 G b3_10) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) b4_7 (b7_0 G b0_7))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (cyc8 0 1 4 5 9 8 2 3 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                              · rcases e34 G with r4_8|b4_8
                                · rcases e38 G with r5_7|b5_7
                                  · rcases e23 G with r2_9|b2_9
                                    · exact Or.inl (cyc8 0 1 6 7 5 9 2 8 rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) r2_8 (r8_0 G r0_8))
                                    · rcases e17 G with r1_10|b1_10
                                      · rcases e10 G with r1_3|b1_3
                                        · exact Or.inl (cyc8 0 5 7 6 1 3 2 8 rfl r0_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_3 (r3_2 G) r2_8 (r8_0 G r0_8))
                                        · exact Or.inr (cyc9 0 1 3 4 2 9 6 10 7 rfl (b0_1 G) b1_3 b3_4 (b4_2 G b2_4) b2_9 (b9_6 G b6_9) b6_10 (b10_7 G b7_10) (b7_0 G b0_7))
                                      · exact Or.inr (cyc9 0 1 10 2 3 4 6 9 7 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_4 b4_6 b6_9 (b9_7 G b7_9) (b7_0 G b0_7))
                                  · exact Or.inr (cyc9 0 2 4 5 7 9 3 10 6 rfl b0_2 b2_4 (b4_5 G) b5_7 b7_9 (b9_3 G b3_9) b3_10 (b10_6 G b6_10) (b6_0 G b0_6))
                                · exact Or.inr (cyc9 0 2 3 4 8 9 6 10 7 rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_7 G b7_10) (b7_0 G b0_7))
                          · exact Or.inr (cyc9 0 1 4 3 2 10 6 9 7 rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) b6_9 (b9_7 G b7_9) (b7_0 G b0_7))
                      · exact Or.inr (cyc9 0 2 3 4 5 10 7 9 6 rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) b7_9 (b9_6 G b6_9) (b6_0 G b0_6))
                  · exact Or.inr (cyc9 0 1 9 3 4 6 7 10 2 rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_4 b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 2 3 10 7 4 6 9 8 rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_4 G b4_7) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 2 3 10 8 9 6 4 7 rfl b0_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) b4_7 (b7_0 G b0_7))
      · exact Or.inr (cyc9 0 2 10 3 9 5 4 6 7 rfl b0_2 b2_10 (b10_3 G b3_10) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b89_144 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r1_8 : G.red 1 8) (b3_9 : G.blue 3 9) (b1_5 : G.blue 1 5) (r7_9 : G.red 7 9) (r6_8 : G.red 6 8) (b5_9 : G.blue 5 9) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e14 G with r1_7|b1_7
  · rcases e20 G with r2_6|b2_6
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (cyc8 0 1 7 9 8 6 2 3 rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
      · rcases e18 G with r2_4|b2_4
        · rcases e28 G with r3_7|b3_7
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (cyc8 0 1 7 9 8 6 2 4 rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
            · rcases e48 G with r8_10|b8_10
              · rcases e41 G with r5_10|b5_10
                · exact Or.inl (cyc8 1 7 3 2 4 5 10 8 rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_1 G r1_8))
                · rcases e44 G with r6_10|b6_10
                  · rcases e47 G with r7_10|b7_10
                    · rcases e11 G with r1_4|b1_4
                      · exact Or.inl (cyc8 1 4 2 3 7 6 10 8 rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_1 G r1_8))
                      · rcases e38 G with r5_7|b5_7
                        · exact Or.inl (cyc8 1 7 5 4 2 6 10 8 rfl r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_6 r6_10 (r10_8 G r8_10) (r8_1 G r1_8))
                        · exact Or.inr (cyc9 0 1 4 6 7 5 9 3 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 2 3 9 5 10 7 6 4 rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · rcases e11 G with r1_4|b1_4
                    · rcases e17 G with r1_10|b1_10
                      · exact Or.inl (cyc8 1 4 2 3 7 6 8 10 rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_1 G r1_10))
                      · exact Or.inr (cyc9 0 1 10 6 4 5 9 3 2 rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 4 6 10 5 9 3 2 rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_5 G b5_10) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · rcases e37 G with r5_6|b5_6
                · exact Or.inl (cyc8 1 7 3 2 4 5 6 8 rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_6 r6_8 (r8_1 G r1_8))
                · rcases e47 G with r7_10|b7_10
                  · rcases e36 G with r4_10|b4_10
                    · rcases e17 G with r1_10|b1_10
                      · exact Or.inl (cyc8 1 7 9 8 6 2 4 10 rfl r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) r2_4 r4_10 (r10_1 G r1_10))
                      · exact Or.inr (cyc9 0 2 3 9 8 10 1 5 4 rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_1 G b1_10) b1_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (cyc9 0 1 5 4 10 8 9 3 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 5 6 7 10 8 9 3 rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · rcases e35 G with r4_9|b4_9
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (cyc8 0 1 7 6 2 4 9 8 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (cyc9 0 1 5 4 6 7 3 9 8 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 1 5 9 4 6 7 3 2 rfl (b0_1 G) b1_5 b5_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e45 G with r7_8|b7_8
          · rcases e31 G with r3_10|b3_10
            · rcases e17 G with r1_10|b1_10
              · exact Or.inl (cyc8 1 7 9 8 6 2 3 10 rfl r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_1 G r1_10))
              · rcases e49 G with r9_10|b9_10
                · exact Or.inl (cyc8 1 7 6 2 3 10 9 8 rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (cyc8 0 1 7 8 6 2 3 10 rfl (r0_1 G) r1_7 r7_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · rcases e47 G with r7_10|b7_10
                    · rcases e44 G with r6_10|b6_10
                      · rcases e10 G with r1_3|b1_3
                        · exact Or.inl (cyc8 1 3 2 6 10 7 9 8 rfl r1_3 (r3_2 G) r2_6 r6_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e37 G with r5_6|b5_6
                          · rcases e34 G with r4_8|b4_8
                            · exact Or.inl (cyc8 2 3 10 7 8 4 5 6 rfl (r2_3 G) r3_10 (r10_7 G r7_10) r7_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6))
                            · exact Or.inr (cyc9 0 2 3 1 5 4 8 9 10 rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 1 3 2 4 6 5 9 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_5 G b5_6) b5_9 b9_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 1 5 4 6 10 9 3 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 5 4 6 7 10 9 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_0 G b0_3))
            · rcases e47 G with r7_10|b7_10
              · rcases e36 G with r4_10|b4_10
                · rcases e44 G with r6_10|b6_10
                  · rcases e28 G with r3_7|b3_7
                    · rcases e48 G with r8_10|b8_10
                      · rcases e19 G with r2_5|b2_5
                        · exact Or.inl (cyc8 1 7 3 2 5 4 10 8 rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_1 G r1_8))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (cyc8 0 1 8 10 6 2 3 7 rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · exact Or.inr (cyc9 0 1 5 9 3 2 4 6 7 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e17 G with r1_10|b1_10
                        · exact Or.inl (cyc8 1 8 9 7 3 2 6 10 rfl r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_1 G r1_10))
                        · exact Or.inr (cyc9 0 1 10 8 9 5 4 2 3 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (cyc9 0 1 5 9 3 7 6 4 2 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 5 9 3 10 6 4 2 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                · rcases e44 G with r6_10|b6_10
                  · rcases e41 G with r5_10|b5_10
                    · rcases e22 G with r2_8|b2_8
                      · rcases e43 G with r6_9|b6_9
                        · rcases e38 G with r5_7|b5_7
                          · rcases e11 G with r1_4|b1_4
                            · exact Or.inl (cyc8 1 4 5 7 9 6 2 8 rfl r1_4 (r4_5 G) r5_7 r7_9 (r9_6 G r6_9) (r6_2 G r2_6) r2_8 (r8_1 G r1_8))
                            · rcases e48 G with r8_10|b8_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (cyc8 0 1 7 6 2 8 10 5 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                · rcases e21 G with r2_7|b2_7
                                  · rcases e35 G with r4_9|b4_9
                                    · exact Or.inl (cyc8 1 7 5 4 9 6 2 8 rfl r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_2 G r2_6) r2_8 (r8_1 G r1_8))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (cyc8 0 1 8 2 6 10 5 7 rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 r6_10 (r10_5 G r5_10) r5_7 (r7_0 G r0_7))
                                      · exact Or.inr (cyc9 0 1 5 9 3 2 4 6 7 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (cyc9 0 1 4 6 7 2 3 9 5 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_0 G b0_5))
                              · exact Or.inr (cyc9 0 1 4 5 9 8 10 3 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 1 5 7 6 4 10 3 2 rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 5 9 6 4 10 3 2 rfl (b0_1 G) b1_5 b5_9 (b9_6 G b6_9) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 1 5 4 10 3 9 8 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · rcases e10 G with r1_3|b1_3
                      · exact Or.inl (cyc8 1 3 2 6 10 7 9 8 rfl r1_3 (r3_2 G) r2_6 r6_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e43 G with r6_9|b6_9
                          · rcases e29 G with r3_8|b3_8
                            · exact Or.inl (cyc8 0 1 8 3 2 6 9 7 rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
                            · exact Or.inr (cyc9 0 1 3 8 9 5 10 4 2 rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 1 3 10 5 9 6 4 2 rfl (b0_1 G) b1_3 b3_10 (b10_5 G b5_10) b5_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 3 9 5 10 4 6 7 rfl (b0_1 G) b1_3 b3_9 (b9_5 G b5_9) b5_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 0 1 5 9 3 10 6 4 2 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
              · exact Or.inr (cyc9 0 1 5 4 6 7 10 3 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 1 5 4 6 7 8 9 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
    · rcases e1 G with r0_3|b0_3
      · rcases e25 G with r3_4|b3_4
        · rcases e34 G with r4_8|b4_8
          · rcases e5 G with r0_7|b0_7
            · rcases e23 G with r2_9|b2_9
              · exact Or.inl (cyc8 0 1 7 6 8 9 2 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
              · rcases e47 G with r7_10|b7_10
                · rcases e36 G with r4_10|b4_10
                  · exact Or.inl (cyc8 0 1 8 6 7 10 4 3 rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_0 G r0_3))
                  · rcases e31 G with r3_10|b3_10
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (cyc8 0 1 7 6 8 4 3 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_3 G r3_4) r3_10 (r10_0 G r0_10))
                      · exact Or.inr (cyc9 0 1 5 9 3 2 6 4 10 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
                    · exact Or.inr (cyc9 0 1 5 9 3 10 4 6 2 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_10 (b10_4 G b4_10) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                · rcases e31 G with r3_10|b3_10
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (cyc8 0 1 7 6 8 4 3 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_3 G r3_4) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (cyc9 0 1 5 9 3 2 6 7 10 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 1 5 4 6 7 10 3 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e39 G with r5_8|b5_8
              · exact Or.inl (cyc8 0 1 7 6 8 5 4 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
              · exact Or.inr (cyc9 0 1 5 8 9 3 2 6 7 rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e38 G with r5_7|b5_7
            · exact Or.inl (cyc8 0 1 8 6 7 5 4 3 rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
            · rcases e35 G with r4_9|b4_9
              · exact Or.inl (cyc8 0 1 7 6 8 9 4 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_0 G r0_3))
              · exact Or.inr (cyc9 0 1 5 7 6 4 9 3 2 rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · rcases e23 G with r2_9|b2_9
          · exact Or.inl (cyc8 0 1 7 6 8 9 2 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
          · rcases e5 G with r0_7|b0_7
            · rcases e37 G with r5_6|b5_6
              · rcases e34 G with r4_8|b4_8
                · rcases e28 G with r3_7|b3_7
                  · exact Or.inl (cyc8 0 1 8 4 5 6 7 3 rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · exact Or.inr (cyc9 0 1 5 4 6 7 3 9 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_2 G b2_9) (b2_0 G b0_2))
                · rcases e26 G with r3_5|b3_5
                  · exact Or.inl (cyc8 0 1 7 9 8 6 5 3 rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_3 G r3_5) (r3_0 G r0_3))
                  · exact Or.inr (cyc9 0 1 5 3 9 8 4 6 2 rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
              · rcases e6 G with r0_8|b0_8
                · rcases e24 G with r2_10|b2_10
                  · rcases e17 G with r1_10|b1_10
                    · exact Or.inl (cyc8 0 3 2 10 1 7 6 8 rfl r0_3 (r3_2 G) r2_10 (r10_1 G r1_10) r1_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                    · rcases e49 G with r9_10|b9_10
                      · exact Or.inl (cyc8 0 3 2 10 9 7 1 8 rfl r0_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_1 G r1_7) r1_8 (r8_0 G r0_8))
                      · exact Or.inr (cyc9 0 1 10 9 3 4 5 6 2 rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_3 G b3_9) b3_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_0 G b0_2))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e31 G with r3_10|b3_10
                      · rcases e44 G with r6_10|b6_10
                        · exact Or.inl (cyc8 0 1 7 9 8 6 10 3 rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_3 G r3_10) (r3_0 G r0_3))
                        · exact Or.inr (cyc9 0 1 5 9 3 4 6 10 2 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_4 b4_6 b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                      · rcases e17 G with r1_10|b1_10
                        · rcases e35 G with r4_9|b4_9
                          · rcases e36 G with r4_10|b4_10
                            · exact Or.inl (cyc8 0 1 7 6 8 9 4 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_0 G r0_10))
                            · exact Or.inr (cyc9 0 1 5 6 4 10 3 9 2 rfl (b0_1 G) b1_5 b5_6 (b6_4 G b4_6) b4_10 (b10_3 G b3_10) b3_9 (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 1 5 6 4 9 3 10 2 rfl (b0_1 G) b1_5 b5_6 (b6_4 G b4_6) b4_9 (b9_3 G b3_9) b3_10 (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 10 3 4 6 5 9 2 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_4 b4_6 (b6_5 G b5_6) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 5 6 4 3 9 2 10 rfl (b0_1 G) b1_5 b5_6 (b6_4 G b4_6) (b4_3 G b3_4) b3_9 (b9_2 G b2_9) b2_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 1 5 4 6 2 3 9 8 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 1 5 4 3 9 2 6 7 rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e45 G with r7_8|b7_8
        · rcases e34 G with r4_8|b4_8
          · rcases e8 G with r0_10|b0_10
            · rcases e36 G with r4_10|b4_10
              · rcases e22 G with r2_8|b2_8
                · rcases e31 G with r3_10|b3_10
                  · exact Or.inl (cyc8 0 1 7 6 8 2 3 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · rcases e49 G with r9_10|b9_10
                    · rcases e47 G with r7_10|b7_10
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (cyc8 0 1 7 8 9 10 4 5 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e35 G with r4_9|b4_9
                          · exact Or.inl (cyc8 0 1 7 6 8 4 9 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_9 r9_10 (r10_0 G r0_10))
                          · rcases e28 G with r3_7|b3_7
                            · exact Or.inl (cyc8 0 1 7 3 2 8 4 10 rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) r4_10 (r10_0 G r0_10))
                            · exact Or.inr (cyc9 0 1 5 4 9 3 7 6 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 1 5 4 6 7 10 3 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · rcases e44 G with r6_10|b6_10
                      · rcases e11 G with r1_4|b1_4
                        · exact Or.inl (cyc8 0 1 4 8 9 7 6 10 rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                        · exact Or.inr (cyc9 0 2 6 4 1 5 9 10 3 rfl b0_2 b2_6 (b6_4 G b4_6) (b4_1 G b1_4) b1_5 b5_9 b9_10 (b10_3 G b3_10) (b3_0 G b0_3))
                      · exact Or.inr (cyc9 0 1 5 4 6 10 9 3 2 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 5 4 6 2 8 9 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
              · rcases e41 G with r5_10|b5_10
                · exact Or.inl (cyc8 0 1 7 6 8 4 5 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                · rcases e31 G with r3_10|b3_10
                  · rcases e21 G with r2_7|b2_7
                    · exact Or.inl (cyc8 0 1 8 6 7 2 3 10 rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (cyc9 0 1 5 10 4 6 7 2 3 rfl (b0_1 G) b1_5 b5_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (cyc9 0 1 5 9 3 10 4 6 2 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_10 (b10_4 G b4_10) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
            · rcases e47 G with r7_10|b7_10
              · rcases e36 G with r4_10|b4_10
                · rcases e49 G with r9_10|b9_10
                  · rcases e17 G with r1_10|b1_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (cyc8 0 1 7 8 9 10 4 5 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e22 G with r2_8|b2_8
                        · rcases e25 G with r3_4|b3_4
                          · exact Or.inl (cyc8 1 7 6 8 2 3 4 10 rfl r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_1 G r1_10))
                          · rcases e21 G with r2_7|b2_7
                            · rcases e37 G with r5_6|b5_6
                              · exact Or.inl (cyc8 1 7 2 8 6 5 4 10 rfl r1_7 (r7_2 G r2_7) r2_8 (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_1 G r1_10))
                              · rcases e24 G with r2_10|b2_10
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (cyc8 0 1 7 2 8 9 10 4 rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e29 G with r3_8|b3_8
                                    · rcases e26 G with r3_5|b3_5
                                      · exact Or.inl (cyc8 1 7 2 8 3 5 4 10 rfl r1_7 (r7_2 G r2_7) r2_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_1 G r1_10))
                                      · rcases e16 G with r1_9|b1_9
                                        · exact Or.inl (cyc8 1 7 2 3 8 4 10 9 rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_4 G r4_8) r4_10 (r10_9 G r9_10) (r9_1 G r1_9))
                                        · rcases e38 G with r5_7|b5_7
                                          · exact Or.inl (cyc8 1 7 5 4 8 3 2 10 rfl r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_1 G r1_10))
                                          · exact Or.inr (cyc9 0 1 9 3 2 6 7 5 4 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (cyc9 0 1 5 9 8 3 2 6 4 rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (cyc9 0 1 5 9 3 4 6 2 10 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_4 b4_6 (b6_2 G b2_6) b2_10 (b10_0 G b0_10))
                            · exact Or.inr (cyc9 0 1 5 9 3 4 6 7 2 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) b3_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 5 4 6 2 8 9 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                    · rcases e24 G with r2_10|b2_10
                      · rcases e28 G with r3_7|b3_7
                        · rcases e44 G with r6_10|b6_10
                          · rcases e10 G with r1_3|b1_3
                            · exact Or.inl (cyc8 1 3 2 10 4 8 6 7 rfl r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                            · exact Or.inr (cyc9 0 2 6 4 5 9 3 1 10 rfl b0_2 b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_1 G b1_3) b1_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 1 10 6 4 5 9 3 2 rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 2 3 7 6 4 5 1 10 rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 1 10 2 6 4 5 9 3 rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_0 G b0_3))
                  · exact Or.inr (cyc9 0 1 5 4 6 2 3 9 10 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 b9_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 1 5 9 3 2 6 4 10 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 1 5 9 3 2 6 7 10 rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_0 G b0_10))
          · exact Or.inr (cyc9 0 1 5 9 8 4 6 2 3 rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (cyc9 0 1 5 4 6 7 8 9 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
  · exact Or.inr (cyc9 0 1 7 6 4 5 9 3 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b89_145 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b1_8 : G.blue 1 8) (r3_5 : G.red 3 5) (r7_9 : G.red 7 9) (r3_6 : G.red 3 6) (r5_8 : G.red 5 8) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e18 G with r2_4|b2_4
  · exact Or.inl (cyc8 2 3 6 7 9 8 5 4 rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
  · rcases e5 G with r0_7|b0_7
    · rcases e16 G with r1_9|b1_9
      · exact Or.inl (cyc8 0 1 9 8 5 3 6 7 rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e29 G with r3_8|b3_8
        · rcases e11 G with r1_4|b1_4
          · exact Or.inl (cyc8 0 1 4 5 3 8 9 7 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
          · rcases e40 G with r5_9|b5_9
            · rcases e9 G with r1_2|b1_2
              · exact Or.inl (cyc8 0 1 2 3 5 8 9 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
              · rcases e47 G with r7_10|b7_10
                · rcases e44 G with r6_10|b6_10
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (cyc8 0 7 10 6 3 5 8 9 rfl r0_7 r7_10 (r10_6 G r6_10) (r6_3 G r3_6) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e45 G with r7_8|b7_8
                      · rcases e36 G with r4_10|b4_10
                        · exact Or.inl (cyc8 3 5 4 10 6 7 9 8 rfl r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (cyc8 0 7 8 9 5 3 6 10 rfl r0_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_6 r6_10 (r10_0 G r0_10))
                          · rcases e31 G with r3_10|b3_10
                            · rcases e42 G with r6_8|b6_8
                              · rcases e12 G with r1_5|b1_5
                                · exact Or.inl (cyc8 0 1 5 3 6 8 9 7 rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e21 G with r2_7|b2_7
                                  · exact Or.inl (cyc8 2 3 5 9 8 6 10 7 rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_7 G r7_10) (r7_2 G r2_7))
                                  · exact Or.inr (cyc9 0 2 7 6 4 5 1 8 9 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e41 G with r5_10|b5_10
                                · rcases e21 G with r2_7|b2_7
                                  · exact Or.inl (cyc8 2 3 6 10 5 8 9 7 rfl (r2_3 G) r3_6 r6_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                                  · exact Or.inr (cyc9 0 1 9 8 6 7 2 4 10 rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_4 b4_10 (b10_0 G b0_10))
                                · exact Or.inr (cyc9 0 2 1 9 8 6 4 5 10 rfl b0_2 (b2_1 G b1_2) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                            · rcases e42 G with r6_8|b6_8
                              · rcases e41 G with r5_10|b5_10
                                · rcases e43 G with r6_9|b6_9
                                  · rcases e21 G with r2_7|b2_7
                                    · exact Or.inl (cyc8 2 3 5 8 9 6 10 7 rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_7 G r7_10) (r7_2 G r2_7))
                                    · exact Or.inr (cyc9 0 9 1 4 6 7 2 3 10 rfl b0_9 (b9_1 G b1_9) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
                                  · exact Or.inr (cyc9 0 1 8 9 6 4 2 3 10 rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · exact Or.inr (cyc9 0 2 3 10 5 4 1 8 9 rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (cyc9 0 1 2 3 10 4 6 8 9 rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e37 G with r5_6|b5_6
                          · exact Or.inl (cyc8 0 3 8 9 5 6 10 7 rfl r0_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 r6_10 (r10_7 G r7_10) (r7_0 G r0_7))
                          · exact Or.inr (cyc9 0 1 2 4 5 6 7 8 9 rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (cyc9 0 1 9 8 7 6 4 2 3 rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · rcases e49 G with r9_10|b9_10
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (cyc8 0 7 6 3 5 8 9 10 rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e48 G with r8_10|b8_10
                        · rcases e30 G with r3_9|b3_9
                          · rcases e12 G with r1_5|b1_5
                            · exact Or.inl (cyc8 0 1 5 3 8 9 10 7 rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (cyc8 0 7 6 3 5 9 10 8 rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e19 G with r2_5|b2_5
                                · exact Or.inl (cyc8 2 3 6 7 9 10 8 5 rfl (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5))
                                · exact Or.inr (cyc9 0 8 9 1 2 5 4 6 10 rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_2 b2_5 (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 1 8 9 3 2 4 6 10 rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 b6_10 (b10_0 G b0_10))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (cyc8 0 3 6 7 10 9 8 5 rfl r0_3 r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                            · exact Or.inr (cyc9 0 1 9 8 10 6 4 2 3 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (cyc9 0 2 1 9 8 10 6 4 5 rfl b0_2 (b2_1 G b1_2) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e31 G with r3_10|b3_10
                        · rcases e3 G with r0_5|b0_5
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (cyc8 0 5 8 9 7 6 3 10 rfl r0_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_0 G r0_10))
                            · rcases e19 G with r2_5|b2_5
                              · exact Or.inl (cyc8 0 5 2 3 6 7 9 8 rfl r0_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (cyc9 0 1 8 9 10 6 4 5 2 rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 2 1 8 9 10 6 4 5 rfl b0_2 (b2_1 G b1_2) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e33 G with r4_7|b4_7
                            · exact Or.inl (cyc8 0 6 3 5 4 7 9 8 rfl r0_6 (r6_3 G r3_6) r3_5 (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (cyc9 0 1 8 9 10 6 7 4 2 rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (cyc9 0 1 8 9 10 3 2 4 6 rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_4 b4_6 (b6_0 G b0_6))
                      · rcases e12 G with r1_5|b1_5
                        · exact Or.inl (cyc8 0 1 5 9 8 3 6 7 rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (cyc9 0 2 1 5 4 6 10 9 8 rfl b0_2 (b2_1 G b1_2) b1_5 (b5_4 G) b4_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                · rcases e8 G with r0_10|b0_10
                  · rcases e48 G with r8_10|b8_10
                    · exact Or.inl (cyc8 0 7 6 3 5 9 8 10 rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · exact Or.inr (cyc9 0 1 9 8 10 7 6 4 2 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e23 G with r2_9|b2_9
                      · exact Or.inl (cyc8 0 7 6 3 2 9 5 8 rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                      · exact Or.inr (cyc9 0 1 8 9 2 4 6 7 10 rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_4 b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                    · exact Or.inr (cyc9 0 8 9 1 2 4 6 7 10 rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_2 b2_4 b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
            · rcases e4 G with r0_6|b0_6
              · rcases e21 G with r2_7|b2_7
                · rcases e38 G with r5_7|b5_7
                  · rcases e9 G with r1_2|b1_2
                    · exact Or.inl (cyc8 0 1 2 3 5 8 9 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (cyc8 0 6 3 2 7 5 8 9 rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e44 G with r6_10|b6_10
                        · rcases e47 G with r7_10|b7_10
                          · rcases e36 G with r4_10|b4_10
                            · exact Or.inl (cyc8 0 6 3 8 5 4 10 7 rfl r0_6 (r6_3 G r3_6) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e31 G with r3_10|b3_10
                              · exact Or.inl (cyc8 0 6 10 3 5 8 9 7 rfl r0_6 r6_10 (r10_3 G r3_10) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 1 8 9 5 4 10 3 2 rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · rcases e48 G with r8_10|b8_10
                            · exact Or.inl (cyc8 0 6 10 8 5 3 2 7 rfl r0_6 r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                            · exact Or.inr (cyc9 0 1 2 4 6 7 10 8 9 rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e48 G with r8_10|b8_10
                            · exact Or.inl (cyc8 0 6 3 2 7 5 8 10 rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) r5_8 r8_10 (r10_0 G r0_10))
                            · exact Or.inr (cyc9 0 2 1 8 10 6 4 5 9 rfl b0_2 (b2_1 G b1_2) b1_8 b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                          · exact Or.inr (cyc9 0 2 1 8 9 5 4 6 10 rfl b0_2 (b2_1 G b1_2) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 1 8 9 5 7 6 4 2 rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 8 9 5 4 6 7 2 rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · rcases e28 G with r3_7|b3_7
                · rcases e44 G with r6_10|b6_10
                  · rcases e48 G with r8_10|b8_10
                    · rcases e21 G with r2_7|b2_7
                      · rcases e38 G with r5_7|b5_7
                        · rcases e17 G with r1_10|b1_10
                          · exact Or.inl (cyc8 0 1 10 6 3 8 5 7 rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_3 G r3_6) r3_8 (r8_5 G r5_8) r5_7 (r7_0 G r0_7))
                          · rcases e24 G with r2_10|b2_10
                            · exact Or.inl (cyc8 2 3 5 8 9 7 6 10 rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10))
                            · exact Or.inr (cyc9 0 2 10 1 8 9 5 4 6 rfl b0_2 b2_10 (b10_1 G b1_10) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (cyc9 0 1 8 9 5 7 6 4 2 rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 1 8 9 5 4 2 7 6 rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (cyc8 0 7 9 8 5 3 6 10 rfl r0_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_6 r6_10 (r10_0 G r0_10))
                      · rcases e47 G with r7_10|b7_10
                        · rcases e24 G with r2_10|b2_10
                          · exact Or.inl (cyc8 2 3 5 8 9 7 6 10 rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10))
                          · exact Or.inr (cyc9 0 2 10 8 1 9 5 4 6 rfl b0_2 b2_10 (b10_8 G b8_10) (b8_1 G b1_8) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (cyc9 0 1 4 5 9 8 10 7 6 rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · rcases e41 G with r5_10|b5_10
                    · rcases e24 G with r2_10|b2_10
                      · exact Or.inl (cyc8 2 3 6 7 9 8 5 10 rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_2 G r2_10))
                      · exact Or.inr (cyc9 0 1 8 9 5 4 2 10 6 rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (cyc9 0 1 8 9 5 10 6 4 2 rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 9 5 4 2 3 7 6 rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e4 G with r0_6|b0_6
          · rcases e14 G with r1_7|b1_7
            · exact Or.inl (cyc8 0 1 7 9 8 5 3 6 rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_6 (r6_0 G r0_6))
            · rcases e19 G with r2_5|b2_5
              · exact Or.inl (cyc8 0 6 3 2 5 8 9 7 rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
              · exact Or.inr (cyc9 1 7 6 4 5 2 3 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
          · rcases e12 G with r1_5|b1_5
            · rcases e30 G with r3_9|b3_9
              · exact Or.inl (cyc8 0 1 5 8 9 3 6 7 rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e13 G with r1_6|b1_6
                · exact Or.inl (cyc8 0 1 6 3 5 8 9 7 rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                · rcases e38 G with r5_7|b5_7
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (cyc8 0 1 5 3 6 7 9 8 rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e40 G with r5_9|b5_9
                      · rcases e33 G with r4_7|b4_7
                        · rcases e24 G with r2_10|b2_10
                          · rcases e49 G with r9_10|b9_10
                            · exact Or.inl (cyc8 0 1 5 3 2 10 9 7 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                            · rcases e36 G with r4_10|b4_10
                              · exact Or.inl (cyc8 0 1 5 3 2 10 4 7 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_4 G r4_10) r4_7 (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 1 6 4 10 9 8 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · rcases e31 G with r3_10|b3_10
                            · rcases e36 G with r4_10|b4_10
                              · exact Or.inl (cyc8 0 1 5 4 10 3 6 7 rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 1 6 4 10 2 3 9 8 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (cyc9 0 1 6 4 2 10 3 9 8 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) b2_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (cyc9 0 1 6 7 4 2 3 9 8 rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (cyc9 0 1 6 4 5 9 8 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 8 3 2 4 5 7 6 rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (cyc9 0 2 3 8 9 1 5 4 6 rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_6 (b6_0 G b0_6))
    · rcases e12 G with r1_5|b1_5
      · rcases e49 G with r9_10|b9_10
        · rcases e30 G with r3_9|b3_9
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (cyc8 0 1 5 3 6 7 9 10 rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 r9_10 (r10_0 G r0_10))
            · rcases e17 G with r1_10|b1_10
              · rcases e47 G with r7_10|b7_10
                · exact Or.inl (cyc8 1 5 8 9 3 6 7 10 rfl r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_10 (r10_1 G r1_10))
                · rcases e29 G with r3_8|b3_8
                  · exact Or.inl (cyc8 1 5 8 3 6 7 9 10 rfl r1_5 r5_8 (r8_3 G r3_8) r3_6 (r6_7 G) r7_9 r9_10 (r10_1 G r1_10))
                  · exact Or.inr (cyc9 0 1 8 3 2 4 6 7 10 rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e45 G with r7_8|b7_8
                · rcases e23 G with r2_9|b2_9
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (cyc8 0 1 5 3 2 9 7 6 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e35 G with r4_9|b4_9
                      · exact Or.inl (cyc8 2 3 6 7 8 5 4 9 rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9))
                      · rcases e47 G with r7_10|b7_10
                        · rcases e10 G with r1_3|b1_3
                          · exact Or.inl (cyc8 1 3 2 9 10 7 8 5 rfl r1_3 (r3_2 G) r2_9 r9_10 (r10_7 G r7_10) r7_8 (r8_5 G r5_8) (r5_1 G r1_5))
                          · exact Or.inr (cyc9 0 2 3 1 8 9 4 6 7 rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 2 4 9 8 1 10 7 6 rfl b0_2 b2_4 b4_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (cyc9 0 7 6 4 2 9 8 1 10 rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_0 G b0_10))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (cyc8 0 1 5 8 9 7 6 3 rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                  · exact Or.inr (cyc9 0 3 2 4 6 7 8 1 10 rfl b0_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 (b8_1 G b1_8) b1_10 (b10_0 G b0_10))
          · exact Or.inr (cyc9 0 1 8 9 3 2 4 6 7 rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e9 G with r1_2|b1_2
          · exact Or.inl (cyc8 1 2 3 6 7 9 8 5 rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (cyc8 0 1 5 8 9 7 6 3 rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
            · rcases e44 G with r6_10|b6_10
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (cyc8 0 1 5 8 9 7 6 10 rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                · exact Or.inr (cyc9 0 7 6 4 2 1 8 9 10 rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_1 G b1_2) b1_8 (b8_9 G) b9_10 (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 1 8 9 10 6 4 2 3 rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
      · rcases e30 G with r3_9|b3_9
        · rcases e23 G with r2_9|b2_9
          · rcases e48 G with r8_10|b8_10
            · rcases e49 G with r9_10|b9_10
              · rcases e29 G with r3_8|b3_8
                · rcases e33 G with r4_7|b4_7
                  · exact Or.inl (cyc8 2 3 6 7 4 5 8 9 rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e43 G with r6_9|b6_9
                    · rcases e36 G with r4_10|b4_10
                      · exact Or.inl (cyc8 3 5 4 10 8 9 7 6 rfl r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6))
                      · rcases e41 G with r5_10|b5_10
                        · rcases e21 G with r2_7|b2_7
                          · exact Or.inl (cyc8 2 3 5 8 10 9 6 7 rfl (r2_3 G) r3_5 r5_8 r8_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e17 G with r1_10|b1_10
                              · exact Or.inl (cyc8 0 1 10 5 3 6 7 9 rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e42 G with r6_8|b6_8
                                · exact Or.inl (cyc8 2 3 5 10 8 6 7 9 rfl (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (cyc8 0 9 7 6 3 5 8 10 rfl r0_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_5 r5_8 r8_10 (r10_0 G r0_10))
                                  · exact Or.inr (cyc9 0 2 7 6 8 1 5 4 10 rfl b0_2 b2_7 (b7_6 G) b6_8 (b8_1 G b1_8) b1_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                            · exact Or.inr (cyc9 0 2 7 6 4 5 1 8 9 rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e44 G with r6_10|b6_10
                          · exact Or.inl (cyc8 2 3 5 8 10 6 7 9 rfl (r2_3 G) r3_5 r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e10 G with r1_3|b1_3
                              · exact Or.inl (cyc8 0 1 3 6 7 9 10 8 rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (cyc9 0 1 3 2 4 5 10 6 7 rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (cyc9 0 2 4 7 6 10 5 1 8 rfl b0_2 b2_4 b4_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_1 G b1_5) b1_8 (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 2 4 5 1 8 9 6 7 rfl b0_2 b2_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (cyc9 0 2 3 8 1 5 4 6 7 rfl b0_2 (b2_3 G) b3_8 (b8_1 G b1_8) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e44 G with r6_10|b6_10
                · exact Or.inl (cyc8 2 3 5 8 10 6 7 9 rfl (r2_3 G) r3_5 r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9))
                · rcases e24 G with r2_10|b2_10
                  · exact Or.inl (cyc8 2 9 7 6 3 5 8 10 rfl r2_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_5 r5_8 r8_10 (r10_2 G r2_10))
                  · exact Or.inr (cyc9 0 1 8 9 10 2 4 6 7 rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e44 G with r6_10|b6_10
              · rcases e24 G with r2_10|b2_10
                · exact Or.inl (cyc8 2 3 5 8 9 7 6 10 rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10))
                · exact Or.inr (cyc9 0 2 10 8 1 5 4 6 7 rfl b0_2 b2_10 (b10_8 G b8_10) (b8_1 G b1_8) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (cyc9 0 2 4 5 1 8 10 6 7 rfl b0_2 b2_4 (b4_5 G) (b5_1 G b1_5) b1_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (cyc9 0 2 9 8 1 5 4 6 7 rfl b0_2 b2_9 (b9_8 G) (b8_1 G b1_8) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (cyc9 0 1 8 9 3 2 4 6 7 rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b89_146 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b1_8 : G.blue 1 8) (r3_5 : G.red 3 5) (r7_9 : G.red 7 9) (r3_6 : G.red 3 6) (b5_8 : G.blue 5 8) (r0_9 : G.red 0 9) (r2_7 : G.red 2 7) : Has 11 8 G.red ∨ Has 11 9 G.blue := by
  rcases e11 G with r1_4|b1_4
  · exact Or.inl (cyc8 0 1 4 5 3 2 7 9 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_0 G r0_9))
  · rcases e23 G with r2_9|b2_9
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (cyc8 0 4 5 3 6 7 2 9 rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
      · rcases e38 G with r5_7|b5_7
        · rcases e13 G with r1_6|b1_6
          · exact Or.inl (cyc8 0 1 6 3 5 7 2 9 rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 r5_7 (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
          · rcases e31 G with r3_10|b3_10
            · rcases e24 G with r2_10|b2_10
              · rcases e17 G with r1_10|b1_10
                · exact Or.inl (cyc8 0 1 10 2 3 5 7 9 rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 r5_7 r7_9 (r9_0 G r0_9))
                · rcases e8 G with r0_10|b0_10
                  · rcases e30 G with r3_9|b3_9
                    · rcases e12 G with r1_5|b1_5
                      · exact Or.inl (cyc8 0 1 5 3 6 7 2 9 rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                      · rcases e36 G with r4_10|b4_10
                        · exact Or.inl (cyc8 0 9 3 2 7 5 4 10 rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                        · rcases e29 G with r3_8|b3_8
                          · exact Or.inl (cyc8 0 9 8 3 5 7 2 10 rfl r0_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_7 (r7_2 G r2_7) r2_10 (r10_0 G r0_10))
                          · rcases e44 G with r6_10|b6_10
                            · exact Or.inl (cyc8 0 9 2 3 5 7 6 10 rfl r0_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (cyc9 0 1 6 10 4 5 8 3 2 rfl (b0_1 G) b1_6 b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 6 4 5 8 9 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · rcases e49 G with r9_10|b9_10
                    · rcases e29 G with r3_8|b3_8
                      · rcases e34 G with r4_8|b4_8
                        · exact Or.inl (cyc8 2 3 6 7 5 4 8 9 rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e19 G with r2_5|b2_5
                          · exact Or.inl (cyc8 2 5 7 6 3 8 9 10 rfl r2_5 r5_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                          · rcases e44 G with r6_10|b6_10
                            · exact Or.inl (cyc8 2 9 8 3 5 7 6 10 rfl r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_7 (r7_6 G) r6_10 (r10_2 G r2_10))
                            · rcases e14 G with r1_7|b1_7
                              · exact Or.inl (cyc8 0 1 7 2 10 3 8 9 rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (cyc9 0 2 5 4 8 1 7 6 10 rfl b0_2 b2_5 (b5_4 G) b4_8 (b8_1 G b1_8) b1_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 2 3 8 5 4 6 1 10 rfl b0_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_1 G b1_6) b1_10 (b10_0 G b0_10))
                    · rcases e10 G with r1_3|b1_3
                      · rcases e20 G with r2_6|b2_6
                        · exact Or.inl (cyc8 0 1 3 5 7 6 2 9 rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                        · exact Or.inr (cyc9 0 1 10 9 8 5 4 6 2 rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 2 3 1 4 5 8 9 10 rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_0 G b0_10))
              · rcases e41 G with r5_10|b5_10
                · rcases e49 G with r9_10|b9_10
                  · rcases e47 G with r7_10|b7_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (cyc8 0 6 3 2 7 5 10 9 rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) r5_10 (r10_9 G r9_10) (r9_0 G r0_9))
                      · rcases e12 G with r1_5|b1_5
                        · exact Or.inl (cyc8 0 1 5 3 2 7 10 9 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e48 G with r8_10|b8_10
                          · exact Or.inl (cyc8 2 3 6 7 5 10 8 9 rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                          · rcases e10 G with r1_3|b1_3
                            · exact Or.inl (cyc8 0 1 3 2 7 5 10 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_10 (r10_9 G r9_10) (r9_0 G r0_9))
                            · exact Or.inr (cyc9 0 1 3 2 10 8 5 4 6 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (cyc9 0 1 8 5 4 6 7 10 2 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 6 4 5 8 9 10 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · rcases e44 G with r6_10|b6_10
                  · rcases e49 G with r9_10|b9_10
                    · rcases e45 G with r7_8|b7_8
                      · rcases e43 G with r6_9|b6_9
                        · rcases e34 G with r4_8|b4_8
                          · exact Or.inl (cyc8 2 3 5 4 8 7 6 9 rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9))
                          · rcases e47 G with r7_10|b7_10
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (cyc8 0 5 3 2 7 6 10 9 rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_0 G r0_9))
                              · rcases e12 G with r1_5|b1_5
                                · exact Or.inl (cyc8 0 1 5 3 2 7 6 9 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e36 G with r4_10|b4_10
                                    · exact Or.inl (cyc8 0 7 2 3 5 4 10 9 rfl r0_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                    · rcases e29 G with r3_8|b3_8
                                      · rcases e17 G with r1_10|b1_10
                                        · exact Or.inl (cyc8 0 1 10 3 2 7 6 9 rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e42 G with r6_8|b6_8
                                          · exact Or.inl (cyc8 0 7 2 3 8 6 10 9 rfl r0_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_6 G r6_8) r6_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                          · rcases e10 G with r1_3|b1_3
                                            · exact Or.inl (cyc8 0 1 3 2 7 6 10 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                            · exact Or.inr (cyc9 0 1 3 2 10 4 6 8 5 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) b4_6 b6_8 (b8_5 G b5_8) (b5_0 G b0_5))
                                      · exact Or.inr (cyc9 0 1 6 4 8 3 2 10 5 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_0 G b0_5))
                                  · exact Or.inr (cyc9 0 2 10 5 1 8 4 6 7 rfl b0_2 b2_10 (b10_5 G b5_10) (b5_1 G b1_5) b1_8 (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (cyc9 0 1 8 5 4 6 7 10 2 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 4 6 9 8 5 10 2 rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 1 4 6 7 8 5 10 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_10 (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 6 4 5 8 9 10 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_0 G b0_2))
                  · rcases e30 G with r3_9|b3_9
                    · rcases e45 G with r7_8|b7_8
                      · rcases e10 G with r1_3|b1_3
                        · rcases e35 G with r4_9|b4_9
                          · exact Or.inl (cyc8 0 1 3 2 7 5 4 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · exact Or.inr (cyc9 0 1 6 4 9 8 5 10 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 2 3 1 8 5 10 6 4 rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_5 G b5_8) b5_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
                      · exact Or.inr (cyc9 0 1 4 5 8 7 6 10 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 6 4 5 8 9 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e44 G with r6_10|b6_10
              · rcases e41 G with r5_10|b5_10
                · rcases e49 G with r9_10|b9_10
                  · rcases e48 G with r8_10|b8_10
                    · exact Or.inl (cyc8 2 3 5 7 6 10 8 9 rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                    · exact Or.inr (cyc9 0 1 6 4 5 8 10 3 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 4 5 8 9 10 3 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 2 3 10 5 8 1 6 4 rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) b5_8 (b8_1 G b1_8) b1_6 (b6_4 G b4_6) (b4_0 G b0_4))
              · exact Or.inr (cyc9 0 1 8 5 4 6 10 3 2 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e10 G with r1_3|b1_3
          · rcases e24 G with r2_10|b2_10
            · rcases e29 G with r3_8|b3_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (cyc8 0 1 3 6 7 9 2 10 rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_2 G r2_9) r2_10 (r10_0 G r0_10))
                · rcases e49 G with r9_10|b9_10
                  · exact Or.inl (cyc8 0 1 3 6 7 2 10 9 rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_9 G r9_10) (r9_0 G r0_9))
                  · exact Or.inr (cyc9 0 1 4 6 7 5 8 9 10 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) b9_10 (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 1 4 6 7 5 8 3 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e42 G with r6_8|b6_8
              · exact Or.inl (cyc8 0 1 3 2 7 6 8 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e47 G with r7_10|b7_10
                · rcases e48 G with r8_10|b8_10
                  · exact Or.inl (cyc8 0 1 3 2 7 10 8 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (cyc9 0 1 4 5 7 6 8 10 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 4 5 8 6 7 10 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 2 3 1 8 5 7 6 4 rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_5 G b5_8) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
    · rcases e37 G with r5_6|b5_6
      · rcases e14 G with r1_7|b1_7
        · rcases e5 G with r0_7|b0_7
          · rcases e35 G with r4_9|b4_9
            · exact Or.inl (cyc8 0 1 7 2 3 5 4 9 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
            · rcases e31 G with r3_10|b3_10
              · rcases e38 G with r5_7|b5_7
                · rcases e48 G with r8_10|b8_10
                  · exact Or.inl (cyc8 0 1 7 2 3 10 8 9 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e49 G with r9_10|b9_10
                    · exact Or.inl (cyc8 0 1 7 5 6 3 10 9 rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_6 (r6_3 G r3_6) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                    · rcases e44 G with r6_10|b6_10
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (cyc8 0 1 7 2 3 5 6 10 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_6 r6_10 (r10_0 G r0_10))
                        · rcases e10 G with r1_3|b1_3
                          · exact Or.inl (cyc8 0 1 3 10 6 5 7 9 rfl (r0_1 G) r1_3 r3_10 (r10_6 G r6_10) (r6_5 G r5_6) r5_7 r7_9 (r9_0 G r0_9))
                          · exact Or.inr (cyc9 0 1 3 2 9 4 5 8 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                      · exact Or.inr (cyc9 0 1 8 5 4 6 10 9 2 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_9 G b9_10) (b9_2 G b2_9) (b2_0 G b0_2))
                · exact Or.inr (cyc9 0 1 4 6 7 5 8 9 2 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e41 G with r5_10|b5_10
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (cyc8 0 1 7 2 3 6 5 10 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_5 G r5_6) r5_10 (r10_0 G r0_10))
                  · exact Or.inr (cyc9 0 1 4 5 8 9 2 3 10 rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 1 4 9 8 5 10 3 2 rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · rcases e12 G with r1_5|b1_5
            · exact Or.inl (cyc8 0 1 5 6 3 2 7 9 rfl (r0_1 G) r1_5 r5_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_9 (r9_0 G r0_9))
            · exact Or.inr (cyc9 0 2 9 8 1 5 4 6 7 rfl b0_2 b2_9 (b9_8 G) (b8_1 G b1_8) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (cyc9 0 1 7 6 4 5 8 9 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
      · rcases e2 G with r0_4|b0_4
        · rcases e45 G with r7_8|b7_8
          · exact Or.inl (cyc8 0 4 5 3 2 7 8 9 rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_0 G r0_9))
          · exact Or.inr (cyc9 0 1 4 5 6 7 8 9 2 rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · rcases e28 G with r3_7|b3_7
          · rcases e14 G with r1_7|b1_7
            · rcases e13 G with r1_6|b1_6
              · rcases e49 G with r9_10|b9_10
                · rcases e31 G with r3_10|b3_10
                  · exact Or.inl (cyc8 0 1 6 7 2 3 10 9 rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                  · rcases e41 G with r5_10|b5_10
                    · exact Or.inl (cyc8 0 1 6 7 3 5 10 9 rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_10 (r10_9 G r9_10) (r9_0 G r0_9))
                    · exact Or.inr (cyc9 0 1 8 9 2 3 10 5 4 rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · rcases e19 G with r2_5|b2_5
                  · exact Or.inl (cyc8 0 1 6 3 5 2 7 9 rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 (r5_2 G r2_5) r2_7 r7_9 (r9_0 G r0_9))
                  · rcases e44 G with r6_10|b6_10
                    · rcases e48 G with r8_10|b8_10
                      · exact Or.inl (cyc8 0 1 7 3 6 10 8 9 rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (cyc9 0 1 4 6 5 8 10 9 2 rfl (b0_1 G) b1_4 b4_6 (b6_5 G b5_6) b5_8 b8_10 (b10_9 G b9_10) (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (cyc9 0 1 4 6 10 9 8 5 2 rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e35 G with r4_9|b4_9
                · exact Or.inl (cyc8 0 1 7 2 3 5 4 9 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e1 G with r0_3|b0_3
                  · rcases e48 G with r8_10|b8_10
                    · rcases e24 G with r2_10|b2_10
                      · exact Or.inl (cyc8 0 1 7 3 2 10 8 9 rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e41 G with r5_10|b5_10
                        · exact Or.inl (cyc8 0 1 7 3 5 10 8 9 rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (cyc9 0 1 6 4 9 8 5 10 2 rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e31 G with r3_10|b3_10
                      · rcases e24 G with r2_10|b2_10
                        · rcases e49 G with r9_10|b9_10
                          · exact Or.inl (cyc8 0 1 7 6 3 2 10 9 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_0 G r0_9))
                          · exact Or.inr (cyc9 0 1 4 6 5 8 10 9 2 rfl (b0_1 G) b1_4 b4_6 (b6_5 G b5_6) b5_8 b8_10 (b10_9 G b9_10) (b9_2 G b2_9) (b2_0 G b0_2))
                        · exact Or.inr (cyc9 0 1 6 5 4 9 8 10 2 rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (cyc9 0 1 4 6 5 8 10 3 2 rfl (b0_1 G) b1_4 b4_6 (b6_5 G b5_6) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (cyc9 0 1 4 6 5 8 9 2 3 rfl (b0_1 G) b1_4 b4_6 (b6_5 G b5_6) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (cyc9 0 1 7 6 4 5 8 9 2 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (cyc9 0 1 8 5 4 6 7 3 2 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
end WildCycles.Nine
