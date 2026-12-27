import DiagonalRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Diagonal
variable (G : Game 12)

theorem b99_71 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_5 : G.red 3 5) (b6_8 : G.blue 6 8) (r5_11 : G.red 5 11) (b6_10 : G.blue 6 10) (r3_9 : G.red 3 9) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e54 G with r7_10|b7_10
  · exact Or.inl (cyc9 0 1 7 10 11 5 9 3 2 rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
  · rcases e19 G with r1_11|b1_11
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (cyc9 0 1 11 10 4 5 9 3 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
      · rcases e7 G with r0_9|b0_9
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (cyc9 0 1 7 6 11 5 9 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e24 G with r2_8|b2_8
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (cyc9 0 1 7 4 5 3 2 8 9 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (cyc9 0 1 11 5 4 3 2 8 9 rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e23 G with r2_7|b2_7
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (cyc9 0 1 7 6 5 3 2 8 9 rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (cyc9 0 1 7 2 3 9 5 11 10 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e16 G with r1_8|b1_8
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (cyc9 0 1 7 2 10 11 5 4 9 rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (cyc9 0 1 7 2 3 9 4 5 11 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (cyc9 0 1 6 7 2 3 5 4 9 rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                · exact Or.inr (cyc9 0 1 6 5 4 3 2 10 11 rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (cyc9 0 1 7 2 10 11 5 4 9 rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                            · exact Or.inr (cyc9 0 1 8 6 5 4 3 2 10 rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (cyc9 0 1 11 5 3 2 7 8 9 rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (cyc9 0 1 10 11 5 3 2 8 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (cyc9 0 1 11 5 9 3 2 7 6 rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (cyc9 0 1 10 7 8 9 4 5 6 rfl (b0_1 G) b1_10 (b10_7 G b7_10) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))
                              · exact Or.inr (cyc9 0 1 2 3 4 5 6 7 10 rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (cyc9 0 1 11 5 4 9 3 2 8 rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (cyc9 0 1 10 11 5 3 2 8 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (cyc9 0 1 10 4 3 2 7 6 8 rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                    · exact Or.inr (cyc9 2 3 4 9 8 6 11 10 7 rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
            · rcases e28 G with r3_4|b3_4
              · rcases e31 G with r3_7|b3_7
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (cyc9 0 1 7 8 9 5 4 3 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (cyc9 0 1 7 6 9 5 4 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (cyc9 0 1 4 3 2 10 11 5 9 rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (cyc9 0 2 3 4 5 11 1 8 9 rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (cyc9 0 2 3 7 1 4 5 11 10 rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (cyc9 0 2 3 7 1 4 5 8 9 rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (cyc9 0 2 3 4 5 11 1 7 6 rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (cyc9 0 1 4 5 11 7 6 3 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (cyc9 0 1 8 5 4 6 3 2 10 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
                                      · exact Or.inr (cyc9 0 1 8 5 4 6 7 11 10 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (cyc9 0 1 8 5 4 6 10 2 3 rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (cyc9 0 1 3 2 8 5 4 6 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (cyc9 0 9 5 4 3 2 1 11 10 rfl r0_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (cyc9 0 1 7 3 8 9 5 11 10 rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (cyc9 1 2 3 8 7 6 11 10 4 rfl b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_1 G b1_4))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (cyc9 0 1 7 6 5 11 10 3 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (cyc9 0 1 4 6 7 8 2 3 10 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (cyc9 0 1 4 5 6 9 8 7 10 rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_0 G b0_10))
                · rcases e44 G with r5_8|b5_8
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (cyc9 0 1 11 5 8 9 4 3 2 rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 2 3 7 6 11 10 4 9 8 rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (cyc9 2 3 7 6 11 10 4 5 8 rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_2 G b2_8))
              · rcases e53 G with r7_9|b7_9
                · rcases e43 G with r5_7|b5_7
                  · rcases e59 G with r9_11|b9_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (cyc9 0 1 6 7 5 11 9 3 2 rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e6 G with r0_8|b0_8
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (cyc9 0 1 7 5 3 10 11 9 8 rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (cyc9 0 1 7 5 3 2 10 11 9 rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (cyc9 0 1 7 6 3 5 11 9 8 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (cyc9 0 2 3 9 8 1 7 5 4 rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (cyc9 0 1 7 6 2 3 5 9 8 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (cyc9 0 2 3 5 4 1 7 9 8 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (cyc9 0 1 7 2 3 5 9 11 10 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (cyc9 1 4 3 2 7 6 11 10 8 rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                                      · exact Or.inr (cyc9 0 1 8 2 3 4 6 7 10 rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                    · exact Or.inr (cyc9 0 1 6 3 2 8 10 4 5 rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (cyc9 0 1 6 7 10 4 3 2 8 rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
                        · exact Or.inr (cyc9 0 1 6 7 10 8 2 3 4 rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_0 G b0_4))
                    · exact Or.inr (cyc9 2 3 4 6 7 10 11 9 8 rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (cyc9 2 3 4 5 7 6 11 10 8 rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                · exact Or.inr (cyc9 2 3 4 6 11 10 7 9 8 rfl (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8))
        · rcases e20 G with r2_4|b2_4
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (cyc9 0 1 7 8 9 3 5 4 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (cyc9 0 1 7 6 3 9 5 4 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e18 G with r1_10|b1_10
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (cyc9 0 1 10 11 8 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (cyc9 0 1 10 11 5 9 3 2 4 rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e42 G with r5_6|b5_6
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (cyc9 0 1 10 11 3 9 5 4 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · exact Or.inr (cyc9 0 4 10 11 3 6 7 8 9 rfl b0_4 b4_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (cyc9 0 4 5 6 7 10 11 8 9 rfl b0_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (cyc9 0 1 2 3 6 4 10 8 9 rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (cyc9 0 1 11 8 9 3 5 4 2 rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (cyc9 0 1 7 6 11 5 9 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e13 G with r1_5|b1_5
                      · rcases e3 G with r0_5|b0_5
                        · rcases e26 G with r2_10|b2_10
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (cyc9 0 1 11 10 2 8 9 3 5 rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                            · exact Or.inr (cyc9 0 1 10 4 6 3 2 8 9 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (cyc9 0 1 10 2 3 6 7 8 9 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (cyc9 0 1 10 11 8 7 6 4 5 rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (cyc9 0 1 5 4 6 7 10 8 9 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e30 G with r3_6|b3_6
            · rcases e12 G with r1_4|b1_4
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (cyc9 0 2 3 6 7 1 4 5 11 rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (cyc9 0 1 7 6 3 5 9 8 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (cyc9 0 9 8 2 4 6 7 10 11 rfl b0_9 (b9_8 G) (b8_2 G b2_8) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e57 G with r8_11|b8_11
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (cyc9 0 1 7 5 11 8 9 3 2 rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (cyc9 0 1 4 5 7 6 10 8 9 rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (cyc9 0 1 4 6 7 10 11 8 9 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · rcases e52 G with r7_8|b7_8
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (cyc9 0 1 6 7 8 9 5 3 2 rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (cyc9 0 1 6 3 2 4 10 8 9 rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e10 G with r1_2|b1_2
                · rcases e8 G with r0_10|b0_10
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (cyc9 0 2 3 9 5 4 1 11 10 rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (cyc9 0 1 4 2 3 6 7 8 9 rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (cyc9 0 9 8 7 6 3 2 4 10 rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 1 2 3 6 4 10 8 9 rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · rcases e2 G with r0_4|b0_4
      · rcases e39 G with r4_9|b4_9
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (cyc9 0 1 7 8 9 4 5 3 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (cyc9 0 1 7 6 2 3 5 9 4 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e6 G with r0_8|b0_8
              · rcases e11 G with r1_3|b1_3
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (cyc9 0 1 7 6 11 5 3 9 8 rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (cyc9 0 1 3 2 10 11 5 9 4 rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (cyc9 0 2 3 1 7 5 4 9 8 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (cyc9 0 1 7 6 9 4 5 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (cyc9 0 1 3 10 11 5 4 9 8 rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (cyc9 0 1 3 5 11 10 4 9 8 rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (cyc9 2 3 10 4 5 7 8 9 6 rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                · rcases e58 G with r9_10|b9_10
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (cyc9 0 4 2 3 5 11 10 9 8 rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (cyc9 1 3 2 4 6 7 8 10 11 rfl b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (cyc9 1 3 2 6 7 8 9 10 11 rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
              · rcases e34 G with r3_10|b3_10
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (cyc9 0 2 3 10 11 5 8 9 4 rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · exact Or.inr (cyc9 0 1 11 10 7 6 4 5 8 rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                · exact Or.inr (cyc9 0 1 11 10 3 2 6 7 8 rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_0 G b0_8))
        · rcases e6 G with r0_8|b0_8
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (cyc9 0 1 7 6 2 3 5 9 8 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e31 G with r3_7|b3_7
              · rcases e35 G with r3_11|b3_11
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (cyc9 0 1 7 6 11 3 5 9 8 rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (cyc9 0 1 5 11 3 7 6 9 8 rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (cyc9 0 1 7 8 9 3 11 5 4 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (cyc9 0 2 3 7 1 4 5 9 8 rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (cyc9 0 1 5 11 10 2 3 9 8 rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (cyc9 1 4 9 8 7 6 2 10 11 rfl b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (cyc9 1 5 4 9 8 6 7 10 11 rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (cyc9 0 1 7 3 2 4 5 9 8 rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (cyc9 2 3 11 10 7 6 8 9 4 rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4))
              · rcases e55 G with r7_11|b7_11
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (cyc9 0 1 7 11 2 3 5 9 8 rfl (r0_1 G) r1_7 r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (cyc9 2 3 7 6 4 9 8 10 11 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (cyc9 2 3 7 11 10 8 9 4 6 rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_2 G b2_6))
          · exact Or.inr (cyc9 0 1 11 10 7 6 4 9 8 rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e52 G with r7_8|b7_8
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (cyc9 0 1 7 8 9 4 5 3 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (cyc9 0 1 11 10 7 6 8 9 4 rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · rcases e49 G with r6_9|b6_9
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (cyc9 0 1 7 6 9 8 5 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (cyc9 0 1 11 10 6 7 8 5 4 rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (cyc9 0 1 11 10 7 8 9 6 4 rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b99_72 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_5 : G.red 3 5) (b6_8 : G.blue 6 8) (r5_11 : G.red 5 11) (b6_10 : G.blue 6 10) (b3_9 : G.blue 3 9) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e20 G with r2_4|b2_4
    · rcases e10 G with r1_2|b1_2
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (cyc9 0 1 7 11 10 9 5 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (cyc9 0 1 7 11 8 9 5 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e1 G with r0_3|b0_3
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (cyc9 0 1 7 8 9 5 4 2 3 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (cyc9 0 1 7 11 10 5 4 2 3 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · rcases e22 G with r2_6|b2_6
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (cyc9 0 1 7 6 2 4 5 11 3 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                    · exact Or.inr (cyc9 3 9 8 7 6 4 5 10 11 rfl b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11))
                  · exact Or.inr (cyc9 2 3 9 8 11 10 5 4 6 rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_2 G b2_6))
            · rcases e18 G with r1_10|b1_10
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (cyc9 1 2 3 5 9 8 7 11 10 rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e14 G with r1_6|b1_6
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (cyc9 0 1 6 7 11 10 5 3 2 rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (cyc9 0 1 10 11 7 3 5 4 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 3 7 6 4 5 10 11 8 9 rfl b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9))
                  · exact Or.inr (cyc9 0 1 6 7 8 11 10 9 3 rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_0 G b0_3))
              · rcases e52 G with r7_8|b7_8
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (cyc9 0 1 7 8 9 5 3 2 4 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (cyc9 0 1 7 8 9 5 11 10 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 0 1 10 2 3 9 8 6 4 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (cyc9 0 1 7 11 10 4 5 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (cyc9 0 1 10 4 6 7 8 9 3 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
      · rcases e2 G with r0_4|b0_4
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (cyc9 0 1 7 11 8 9 5 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e4 G with r0_6|b0_6
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (cyc9 0 1 4 2 3 5 11 7 6 rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (cyc9 1 2 3 9 8 11 10 6 4 rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_1 G b1_4))
            · exact Or.inr (cyc9 0 1 2 3 9 8 11 10 6 rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
        · exact Or.inr (cyc9 0 1 2 3 9 8 10 6 4 rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
    · rcases e8 G with r0_10|b0_10
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (cyc9 0 2 3 5 4 1 7 11 10 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e6 G with r0_8|b0_8
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (cyc9 0 1 7 11 2 3 5 9 8 rfl (r0_1 G) r1_7 r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e53 G with r7_9|b7_9
              · rcases e31 G with r3_7|b3_7
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (cyc9 0 1 10 11 5 3 7 9 8 rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (cyc9 1 4 6 8 9 3 2 11 10 rfl b1_4 b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (cyc9 2 4 6 7 3 9 8 10 11 rfl b2_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e37 G with r4_7|b4_7
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (cyc9 0 2 3 5 4 7 1 11 10 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (cyc9 1 4 2 3 9 7 6 10 11 rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (cyc9 0 2 3 6 7 11 5 9 8 rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (cyc9 2 3 6 4 7 9 8 10 11 rfl (b2_3 G) b3_6 (b6_4 G b4_6) b4_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (cyc9 0 1 2 3 5 9 7 11 10 rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (cyc9 0 1 7 9 8 11 5 3 2 rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (cyc9 1 2 3 9 8 11 10 6 4 rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_1 G b1_4))
            · exact Or.inr (cyc9 0 1 4 2 3 9 7 6 8 rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_0 G b0_8))
      · rcases e16 G with r1_8|b1_8
        · rcases e59 G with r9_11|b9_11
          · rcases e12 G with r1_4|b1_4
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (cyc9 0 1 8 9 11 7 5 3 2 rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (cyc9 2 3 9 8 10 6 7 5 4 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (cyc9 0 1 4 2 3 9 8 6 10 rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_0 G b0_10))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (cyc9 0 2 3 5 9 8 1 7 6 rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (cyc9 0 1 8 9 5 11 10 3 2 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e13 G with r1_5|b1_5
                · rcases e52 G with r7_8|b7_8
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (cyc9 0 1 5 9 8 7 11 3 2 rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (cyc9 0 2 3 5 4 1 7 8 9 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (cyc9 0 6 4 2 3 11 10 8 9 rfl b0_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (cyc9 0 1 4 2 3 9 8 6 10 rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 2 3 9 11 10 8 7 6 4 rfl (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                · exact Or.inr (cyc9 0 1 5 4 2 3 9 8 6 rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
        · exact Or.inr (cyc9 0 1 8 9 3 2 4 6 10 rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 b6_10 (b10_0 G b0_10))
  · rcases e18 G with r1_10|b1_10
    · rcases e20 G with r2_4|b2_4
      · rcases e1 G with r0_3|b0_3
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (cyc9 0 1 10 11 8 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (cyc9 0 3 2 4 5 11 10 1 7 rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_0 G r0_7))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (cyc9 0 1 10 11 5 9 4 2 3 rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (cyc9 0 1 10 11 5 9 8 2 3 rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                · exact Or.inr (cyc9 2 3 9 4 6 7 11 10 8 rfl (b2_3 G) b3_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
        · rcases e16 G with r1_8|b1_8
          · rcases e27 G with r2_11|b2_11
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (cyc9 0 2 11 10 1 8 9 5 4 rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (cyc9 0 3 9 8 10 11 7 6 4 rfl b0_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (cyc9 0 2 3 5 11 10 1 8 9 rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (cyc9 0 3 2 11 7 6 10 8 9 rfl b0_3 (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e22 G with r2_6|b2_6
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (cyc9 0 2 6 7 1 10 11 5 4 rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (cyc9 0 3 9 8 10 11 7 6 4 rfl b0_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · exact Or.inr (cyc9 0 1 8 10 11 7 6 2 3 rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (cyc9 2 3 9 8 10 11 7 6 4 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
    · rcases e20 G with r2_4|b2_4
      · rcases e6 G with r0_8|b0_8
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (cyc9 0 1 7 6 2 3 5 9 8 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (cyc9 0 1 7 4 2 3 5 9 8 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
            · exact Or.inr (cyc9 2 3 9 8 10 11 7 4 6 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) b4_6 (b6_2 G b2_6))
        · rcases e30 G with r3_6|b3_6
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (cyc9 0 1 7 6 3 5 11 10 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (cyc9 0 1 7 6 3 2 4 5 9 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
              · exact Or.inr (cyc9 0 8 6 7 11 10 2 3 9 rfl b0_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
          · exact Or.inr (cyc9 0 1 10 11 7 6 3 9 8 rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (cyc9 2 3 9 8 10 11 7 6 4 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))

theorem b99_73 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_5 : G.red 3 5) (b6_8 : G.blue 6 8) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e33 G with r3_9|b3_9
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (cyc9 0 1 10 11 4 5 9 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
      · rcases e23 G with r2_7|b2_7
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (cyc9 0 1 10 11 8 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e7 G with r0_9|b0_9
            · rcases e40 G with r4_10|b4_10
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (cyc9 0 1 7 6 11 10 4 5 9 rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (cyc9 0 1 7 11 10 4 5 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (cyc9 0 1 10 4 5 9 3 2 7 rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (cyc9 0 2 3 5 4 10 1 8 9 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (cyc9 0 1 8 10 11 5 4 6 7 rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (cyc9 0 1 10 11 7 2 3 5 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                · rcases e30 G with r3_6|b3_6
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (cyc9 0 1 4 5 9 3 6 7 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (cyc9 0 1 7 6 3 2 5 9 8 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (cyc9 0 1 10 11 3 6 7 2 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                            · exact Or.inr (cyc9 2 5 4 6 7 11 10 8 9 rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                          · exact Or.inr (cyc9 2 3 11 7 6 8 10 4 5 rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (cyc9 0 1 7 6 3 2 4 5 9 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (cyc9 0 1 10 11 9 3 6 7 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (cyc9 0 1 10 6 7 2 3 5 9 rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                              · exact Or.inr (cyc9 0 1 4 5 11 7 6 10 8 rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (cyc9 0 1 4 2 3 7 11 9 8 rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e24 G with r2_8|b2_8
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (cyc9 0 1 4 5 3 9 8 2 7 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_0 G r0_7))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (cyc9 0 1 4 5 3 2 7 6 9 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (cyc9 1 4 5 3 9 8 2 11 10 rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (cyc9 2 3 6 9 8 10 4 5 11 rfl (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11))
                      · exact Or.inr (cyc9 2 3 6 7 11 5 4 10 8 rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_2 G b2_8))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (cyc9 0 1 10 11 9 3 2 7 6 rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (cyc9 0 1 10 11 9 3 5 4 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (cyc9 0 1 7 2 3 5 10 11 9 rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · exact Or.inr (cyc9 0 1 4 5 10 8 11 7 6 rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (cyc9 0 1 4 5 11 7 9 8 6 rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e52 G with r7_8|b7_8
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (cyc9 0 1 2 3 5 9 8 7 6 rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (cyc9 0 1 4 10 8 9 11 7 6 rfl (b0_1 G) b1_4 b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e42 G with r5_6|b5_6
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (cyc9 0 1 7 6 5 3 2 8 9 rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (cyc9 2 3 6 7 11 5 4 10 8 rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_2 G b2_8))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (cyc9 0 1 10 11 2 3 5 9 8 rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (cyc9 2 3 6 5 4 10 8 9 11 rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                                  · exact Or.inr (cyc9 0 1 4 5 6 7 11 9 8 rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (cyc9 2 3 6 4 5 11 7 8 9 rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9))
                            · exact Or.inr (cyc9 0 1 4 5 11 8 7 6 3 rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                        · exact Or.inr (cyc9 1 2 3 6 8 9 11 5 4 rfl b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
            · rcases e12 G with r1_4|b1_4
              · rcases e5 G with r0_7|b0_7
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (cyc9 0 2 3 9 5 4 1 6 7 rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (cyc9 0 1 6 4 5 11 10 8 9 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (cyc9 0 7 6 4 5 11 10 8 9 rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e55 G with r7_11|b7_11
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (cyc9 0 1 10 11 7 6 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (cyc9 0 1 4 6 5 11 10 8 9 rfl (b0_1 G) b1_4 b4_6 (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (cyc9 0 1 4 5 11 7 6 8 9 rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e35 G with r3_11|b3_11
          · rcases e25 G with r2_9|b2_9
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (cyc9 0 1 10 11 3 4 5 9 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
              · exact Or.inr (cyc9 2 3 4 5 11 10 8 6 7 rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (cyc9 2 7 6 4 5 11 10 8 9 rfl b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
          · rcases e40 G with r4_10|b4_10
            · rcases e53 G with r7_9|b7_9
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (cyc9 0 1 10 4 5 7 9 3 2 rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (cyc9 2 3 11 10 8 6 4 5 7 rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7))
              · exact Or.inr (cyc9 2 3 11 5 4 6 8 9 7 rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
            · exact Or.inr (cyc9 2 3 11 5 4 10 8 6 7 rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
    · rcases e22 G with r2_6|b2_6
      · rcases e20 G with r2_4|b2_4
        · rcases e31 G with r3_7|b3_7
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (cyc9 1 7 3 2 4 5 9 11 10 rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_1 G r1_10))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (cyc9 0 1 7 3 2 4 5 9 8 rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e54 G with r7_10|b7_10
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (cyc9 0 1 10 11 8 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (cyc9 0 1 4 5 9 8 7 3 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (cyc9 0 1 4 5 3 7 10 11 2 rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                        · exact Or.inr (cyc9 2 3 9 8 7 6 4 5 11 rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (cyc9 0 1 10 7 3 2 4 5 9 rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (cyc9 0 1 10 7 8 9 5 3 2 rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (cyc9 0 1 4 6 7 8 10 11 9 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (cyc9 1 7 6 2 4 5 3 11 10 rfl r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_1 G r1_10))
                  · exact Or.inr (cyc9 3 9 8 10 7 6 4 5 11 rfl b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11))
          · exact Or.inr (cyc9 3 7 6 4 5 11 10 8 9 rfl b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9))
        · rcases e55 G with r7_11|b7_11
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (cyc9 0 1 10 11 7 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (cyc9 0 1 7 11 8 9 5 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (cyc9 2 3 9 7 6 8 11 5 4 rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
          · exact Or.inr (cyc9 2 3 9 8 6 7 11 5 4 rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
      · exact Or.inr (cyc9 2 3 9 8 10 11 5 4 6 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6))
  · rcases e52 G with r7_8|b7_8
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (cyc9 0 1 7 8 9 5 4 3 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (cyc9 0 1 6 7 8 9 5 3 2 rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (cyc9 0 1 7 8 9 4 5 3 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e27 G with r2_11|b2_11
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (cyc9 0 1 7 8 9 5 3 2 11 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (cyc9 2 3 5 9 8 7 6 10 11 rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
                · exact Or.inr (cyc9 0 1 6 10 8 9 4 5 11 rfl (b0_1 G) b1_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
            · exact Or.inr (cyc9 1 6 8 9 4 3 2 11 10 rfl b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e7 G with r0_9|b0_9
      · rcases e37 G with r4_7|b4_7
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (cyc9 0 1 7 4 5 9 8 3 2 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e26 G with r2_10|b2_10
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (cyc9 0 1 7 4 5 3 2 10 11 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (cyc9 0 1 10 8 7 6 4 5 11 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
            · exact Or.inr (cyc9 2 3 8 7 6 4 5 11 10 rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
        · rcases e30 G with r3_6|b3_6
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (cyc9 0 1 7 6 3 5 9 8 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (cyc9 0 1 7 6 3 2 4 5 9 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
              · rcases e1 G with r0_3|b0_3
                · rcases e58 G with r9_10|b9_10
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (cyc9 0 2 3 6 7 1 11 10 9 rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e6 G with r0_8|b0_8
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (cyc9 0 1 7 6 3 11 10 9 8 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (cyc9 0 1 7 6 10 9 5 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (cyc9 2 3 11 5 4 7 6 10 8 rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_2 G b2_8))
                        · exact Or.inr (cyc9 0 1 10 11 5 4 6 7 8 rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                      · exact Or.inr (cyc9 1 3 2 4 6 7 8 10 11 rfl b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (cyc9 0 2 3 6 7 1 4 5 9 rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e35 G with r3_11|b3_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (cyc9 0 1 7 6 10 11 3 5 9 rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_0 G r0_9))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (cyc9 0 1 7 6 3 5 9 8 11 rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (cyc9 0 1 7 6 9 5 2 3 11 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                      · exact Or.inr (cyc9 2 4 6 7 8 9 10 11 5 rfl b2_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                                    · exact Or.inr (cyc9 2 4 5 11 10 9 6 7 8 rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8))
                                  · exact Or.inr (cyc9 1 4 2 3 7 6 8 9 10 rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                                · exact Or.inr (cyc9 0 1 4 2 8 9 10 6 7 rfl (b0_1 G) b1_4 (b4_2 G b2_4) b2_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (cyc9 1 3 2 4 6 7 8 9 10 rfl b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                        · exact Or.inr (cyc9 1 4 5 11 3 2 8 9 10 rfl b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                    · exact Or.inr (cyc9 0 1 10 8 6 7 4 5 11 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (cyc9 0 1 10 8 6 7 4 2 3 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · rcases e26 G with r2_10|b2_10
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (cyc9 0 1 7 11 10 2 3 5 9 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
              · rcases e25 G with r2_9|b2_9
                · rcases e2 G with r0_4|b0_4
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (cyc9 0 1 7 6 9 2 3 5 4 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (cyc9 0 1 8 9 5 3 2 10 11 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (cyc9 0 1 10 8 6 7 4 5 11 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · exact Or.inr (cyc9 1 8 9 6 7 4 5 11 10 rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (cyc9 0 1 10 8 6 7 11 5 4 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (cyc9 2 3 6 4 5 11 7 8 9 rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (cyc9 2 3 6 8 7 4 5 11 10 rfl (b2_3 G) b3_6 b6_8 (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
      · exact Or.inr (cyc9 0 1 10 11 5 4 6 8 9 rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))

theorem b99_74 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_5 : G.blue 3 5) (r6_9 : G.red 6 9) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (cyc9 0 1 7 6 9 5 4 3 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
  · rcases e27 G with r2_11|b2_11
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (cyc9 0 1 4 5 9 6 7 11 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e24 G with r2_8|b2_8
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (cyc9 0 1 7 6 9 5 10 11 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e9 G with r0_11|b0_11
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (cyc9 0 1 7 6 9 5 4 10 11 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (cyc9 0 1 7 6 9 8 2 3 11 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                · rcases e3 G with r0_5|b0_5
                  · rcases e52 G with r7_8|b7_8
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (cyc9 0 1 7 6 9 5 4 2 11 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_0 G r0_11))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (cyc9 0 1 3 2 8 7 6 9 5 rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (cyc9 0 1 7 6 11 2 8 9 5 rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (cyc9 0 1 7 6 8 2 3 9 5 rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (cyc9 0 1 7 6 9 3 2 11 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (cyc9 0 1 7 4 5 9 3 2 11 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                                  · exact Or.inr (cyc9 0 1 3 2 4 7 6 8 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (cyc9 0 1 7 4 5 9 8 2 11 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                              · exact Or.inr (cyc9 1 3 9 8 10 11 6 7 4 rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_1 G b1_4))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (cyc9 0 1 7 6 9 10 11 2 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (cyc9 3 5 4 6 7 8 9 10 11 rfl b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11))
                      · exact Or.inr (cyc9 0 1 4 6 7 8 10 11 3 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (cyc9 0 1 8 9 6 7 3 2 11 rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (cyc9 0 1 7 3 2 8 9 10 11 rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (cyc9 0 1 8 9 10 11 3 4 5 rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (cyc9 0 1 4 6 7 3 11 10 5 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
            · rcases e33 G with r3_9|b3_9
              · rcases e52 G with r7_8|b7_8
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (cyc9 0 1 7 8 2 3 9 5 4 rfl (r0_1 G) r1_7 r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (cyc9 0 1 7 8 9 6 10 11 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (cyc9 0 1 3 9 6 7 11 10 2 rfl (r0_1 G) r1_3 r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e43 G with r5_7|b5_7
                            · rcases e7 G with r0_9|b0_9
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (cyc9 0 1 3 2 11 10 4 5 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (cyc9 0 1 10 11 2 8 7 6 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (cyc9 0 1 3 2 11 6 7 5 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                                    · exact Or.inr (cyc9 0 1 4 5 3 2 10 6 11 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_6 G b6_10) b6_11 (b11_0 G b0_11))
                              · exact Or.inr (cyc9 0 1 4 5 3 2 10 8 9 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (cyc9 0 1 4 3 5 7 6 10 11 rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (cyc9 0 1 6 4 5 3 2 10 11 rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e54 G with r7_10|b7_10
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (cyc9 0 1 9 5 4 7 10 11 2 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (cyc9 0 4 5 3 1 9 8 10 11 rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (cyc9 0 1 3 5 4 6 7 10 11 rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (cyc9 0 1 3 5 4 7 6 10 11 rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e1 G with r0_3|b0_3
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (cyc9 0 1 7 6 9 10 11 2 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (cyc9 0 1 4 6 7 8 9 10 11 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (cyc9 0 3 5 4 6 7 8 10 11 rfl b0_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (cyc9 0 1 4 5 3 9 8 10 11 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e8 G with r0_10|b0_10
          · rcases e47 G with r5_11|b5_11
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (cyc9 0 1 7 11 5 9 8 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e53 G with r7_9|b7_9
                · rcases e4 G with r0_6|b0_6
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (cyc9 0 1 7 9 8 4 5 11 2 rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (cyc9 0 1 7 9 5 4 2 11 10 rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (cyc9 0 1 7 6 9 3 2 11 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (cyc9 0 1 7 6 9 5 10 11 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (cyc9 0 2 3 7 6 9 5 11 10 rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (cyc9 0 6 7 1 8 9 5 11 10 rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (cyc9 0 1 7 6 9 5 4 11 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (cyc9 0 1 7 6 9 5 2 11 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (cyc9 1 4 11 10 5 2 3 9 8 rfl b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                                    · exact Or.inr (cyc9 0 1 4 5 10 8 2 3 7 rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
                                · exact Or.inr (cyc9 0 1 4 2 3 9 8 10 11 rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e17 G with r1_9|b1_9
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (cyc9 0 1 7 6 10 11 5 4 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (cyc9 0 1 7 8 9 6 10 11 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (cyc9 0 1 4 5 3 2 8 7 6 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (cyc9 0 1 9 8 2 3 5 4 6 rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (cyc9 0 1 4 5 3 2 8 10 6 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_6 G b6_10) (b6_0 G b0_6))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (cyc9 0 1 7 6 9 5 11 2 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (cyc9 0 1 4 6 7 9 8 2 3 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · rcases e6 G with r0_8|b0_8
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (cyc9 0 8 9 6 7 3 2 11 10 rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (cyc9 2 3 7 6 4 5 11 10 8 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (cyc9 0 1 7 6 9 3 2 11 10 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (cyc9 0 2 4 5 9 6 7 11 10 rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (cyc9 0 1 4 2 3 5 11 10 8 rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (cyc9 0 1 7 6 9 5 4 11 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e58 G with r9_10|b9_10
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (cyc9 0 1 7 11 10 9 6 3 2 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e16 G with r1_8|b1_8
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (cyc9 0 1 8 9 10 11 7 3 2 rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 0 1 4 6 7 3 2 8 10 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 1 8 2 3 5 4 11 10 rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 1 4 5 3 2 8 9 10 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
    · rcases e6 G with r0_8|b0_8
      · rcases e18 G with r1_10|b1_10
        · rcases e52 G with r7_8|b7_8
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (cyc9 0 1 10 11 7 6 9 5 4 rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (cyc9 0 1 10 11 7 6 9 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (cyc9 0 2 1 10 11 7 6 9 8 rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (cyc9 0 1 2 11 10 8 9 3 4 rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_4 (b4_0 G b0_4))
          · exact Or.inr (cyc9 2 3 5 4 6 7 8 10 11 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e2 G with r0_4|b0_4
          · rcases e52 G with r7_8|b7_8
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (cyc9 0 2 3 11 7 6 9 5 4 rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e25 G with r2_9|b2_9
                · rcases e4 G with r0_6|b0_6
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (cyc9 0 1 7 11 10 3 2 9 6 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (cyc9 0 2 9 6 7 11 10 5 4 rfl r0_2 r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (cyc9 0 1 7 11 10 4 5 9 2 rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (cyc9 0 1 2 3 7 6 9 5 4 rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (cyc9 0 1 2 9 6 7 8 5 4 rfl (r0_1 G) r1_2 r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (cyc9 2 3 7 6 4 5 8 10 11 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (cyc9 0 2 3 7 6 8 9 5 4 rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (cyc9 0 2 3 7 11 8 9 5 4 rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (cyc9 1 2 3 5 4 6 8 11 10 rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 b8_11 (b11_10 G) (b10_1 G b1_10))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (cyc9 0 4 5 11 1 7 6 9 8 rfl r0_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (cyc9 1 2 3 7 6 4 5 10 11 rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (cyc9 1 2 3 7 6 4 5 11 10 rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (cyc9 0 1 10 11 2 3 5 4 6 rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e51 G with r6_11|b6_11
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (cyc9 0 1 7 10 11 6 9 5 4 rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (cyc9 2 3 5 4 6 7 10 8 9 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (cyc9 2 3 5 4 6 11 10 8 9 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (cyc9 2 3 5 4 6 7 8 10 11 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e32 G with r3_8|b3_8
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (cyc9 0 1 7 6 5 9 8 3 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (cyc9 0 1 10 11 2 3 5 6 4 rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_6 (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e31 G with r3_7|b3_7
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (cyc9 0 2 3 7 11 10 6 9 8 rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (cyc9 0 1 4 5 9 6 7 3 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e21 G with r2_5|b2_5
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (cyc9 0 1 11 7 3 2 5 9 8 rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (cyc9 0 1 7 3 2 5 4 9 8 rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (cyc9 0 1 10 11 2 3 8 9 4 rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e5 G with r0_7|b0_7
                          · rcases e57 G with r8_11|b8_11
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (cyc9 0 1 9 8 11 6 7 3 2 rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (cyc9 0 1 10 6 11 2 3 5 4 rfl (b0_1 G) b1_10 (b10_6 G b6_10) b6_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (cyc9 0 1 10 8 11 2 3 5 4 rfl (b0_1 G) b1_10 (b10_8 G b8_10) b8_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (cyc9 0 1 4 3 2 11 10 6 7 rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 1 9 8 10 11 2 3 4 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                    · exact Or.inr (cyc9 0 1 4 3 2 11 10 8 9 rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (cyc9 0 1 10 11 2 3 7 6 4 rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e12 G with r1_4|b1_4
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (cyc9 0 1 4 5 9 6 7 11 10 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e33 G with r3_9|b3_9
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (cyc9 0 2 3 9 5 4 1 7 6 rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (cyc9 0 6 4 5 3 2 11 10 8 rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · rcases e5 G with r0_7|b0_7
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (cyc9 0 1 4 5 9 6 10 11 7 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e24 G with r2_8|b2_8
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (cyc9 0 2 3 1 4 5 9 6 7 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (cyc9 0 1 4 11 7 6 9 8 2 rfl (r0_1 G) r1_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (cyc9 0 1 4 5 9 6 7 8 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                        · exact Or.inr (cyc9 0 1 3 2 11 4 6 7 8 rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                  · exact Or.inr (cyc9 2 8 9 3 5 4 6 10 11 rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_2 G b2_11))
              · exact Or.inr (cyc9 0 7 6 4 3 2 11 10 8 rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (cyc9 0 1 4 5 3 2 11 10 8 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b99_75 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_5 : G.blue 3 5) (r6_9 : G.red 6 9) (b7_11 : G.blue 7 11) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e24 G with r2_8|b2_8
  · rcases e33 G with r3_9|b3_9
    · rcases e12 G with r1_4|b1_4
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (cyc9 0 2 3 9 6 7 1 4 5 rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) (r5_0 G r0_5))
        · rcases e26 G with r2_10|b2_10
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (cyc9 0 1 4 5 9 3 2 10 11 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e16 G with r1_8|b1_8
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (cyc9 0 1 4 5 9 6 11 10 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e23 G with r2_7|b2_7
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (cyc9 0 1 8 9 5 4 11 10 2 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (cyc9 0 1 4 5 9 6 7 3 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (cyc9 1 4 5 9 6 7 2 3 8 rfl r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_1 G r1_8))
                        · exact Or.inr (cyc9 0 5 4 6 7 3 8 10 11 rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (cyc9 0 1 7 6 9 5 4 10 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 0 5 3 2 7 6 4 10 11 rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (cyc9 0 1 8 10 11 7 6 4 5 rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e1 G with r0_3|b0_3
            · rcases e57 G with r8_11|b8_11
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (cyc9 1 4 5 9 3 2 8 11 10 rfl r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (cyc9 0 1 4 5 9 8 11 2 3 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (cyc9 0 1 10 2 11 7 6 4 5 rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (cyc9 2 3 5 4 6 7 11 8 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) b8_10 (b10_2 G b2_10))
            · exact Or.inr (cyc9 0 3 2 10 11 7 6 4 5 rfl b0_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e26 G with r2_10|b2_10
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (cyc9 0 1 7 6 9 3 2 10 11 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e34 G with r3_10|b3_10
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (cyc9 0 1 7 6 9 8 3 10 2 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (cyc9 0 1 7 6 9 8 2 10 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_3 G r3_10) (r3_0 G r0_3))
                · exact Or.inr (cyc9 0 1 4 6 7 11 10 8 3 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_0 G b0_3))
            · rcases e3 G with r0_5|b0_5
              · rcases e59 G with r9_11|b9_11
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (cyc9 0 1 7 6 2 10 11 9 5 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                  · exact Or.inr (cyc9 0 1 4 5 3 2 6 7 11 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (cyc9 0 1 4 5 3 10 8 9 11 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
              · exact Or.inr (cyc9 0 1 4 6 7 11 10 3 5 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_0 G b0_5))
        · rcases e57 G with r8_11|b8_11
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (cyc9 0 1 7 6 9 3 2 8 11 rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (cyc9 0 1 7 10 11 8 9 3 2 rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (cyc9 0 1 4 5 3 2 10 7 11 rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_7 G b7_10) b7_11 (b11_0 G b0_11))
          · exact Or.inr (cyc9 2 3 5 4 6 7 11 8 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) b8_10 (b10_2 G b2_10))
    · exact Or.inr (cyc9 3 5 4 6 7 11 10 8 9 rfl b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9))
  · exact Or.inr (cyc9 2 3 5 4 6 7 11 10 8 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))

theorem b99_76 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_5 : G.blue 3 5) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e41 G with r4_11|b4_11
    · rcases e35 G with r3_11|b3_11
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (cyc9 0 1 7 8 9 5 4 11 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e11 G with r1_3|b1_3
          · rcases e26 G with r2_10|b2_10
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (cyc9 0 1 7 6 5 4 11 3 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (cyc9 0 1 8 9 5 4 11 3 2 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e2 G with r0_4|b0_4
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (cyc9 0 1 3 11 10 2 9 5 4 rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (cyc9 0 2 3 1 7 6 11 4 5 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (cyc9 0 1 8 7 6 9 2 3 5 rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                      · exact Or.inr (cyc9 2 3 5 4 6 11 10 8 9 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (cyc9 0 1 3 9 5 4 11 10 2 rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 0 1 8 7 6 9 3 5 4 rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e57 G with r8_11|b8_11
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (cyc9 0 1 7 4 5 9 8 11 2 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · exact Or.inr (cyc9 2 3 5 4 7 6 9 8 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10))
              · exact Or.inr (cyc9 2 3 5 4 6 7 8 11 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_2 G b2_10))
          · rcases e6 G with r0_8|b0_8
            · rcases e8 G with r0_10|b0_10
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (cyc9 0 8 9 5 4 11 3 2 10 rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                · rcases e13 G with r1_5|b1_5
                  · rcases e5 G with r0_7|b0_7
                    · rcases e57 G with r8_11|b8_11
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (cyc9 0 1 5 4 11 2 3 6 7 rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (cyc9 0 1 5 4 11 3 2 6 7 rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (cyc9 0 1 5 4 9 8 11 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (cyc9 2 3 5 4 9 6 7 8 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_2 G b2_10))
                          · exact Or.inr (cyc9 0 1 3 2 10 8 7 6 4 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                      · exact Or.inr (cyc9 2 3 5 4 6 7 8 11 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (cyc9 0 1 3 2 10 8 9 6 7 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 1 3 2 10 8 7 6 4 5 rfl b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
              · exact Or.inr (cyc9 0 1 3 5 4 6 7 8 10 rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (cyc9 0 1 7 9 5 4 11 3 2 rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (cyc9 0 1 3 5 4 6 7 9 8 rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (cyc9 0 1 7 8 9 5 4 11 2 rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e16 G with r1_8|b1_8
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (cyc9 0 1 8 9 5 4 11 10 2 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e58 G with r9_10|b9_10
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (cyc9 0 1 7 4 5 9 10 11 2 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · exact Or.inr (cyc9 2 3 5 4 7 6 9 8 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10))
              · exact Or.inr (cyc9 2 3 5 4 6 7 8 9 10 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_2 G b2_10))
          · rcases e18 G with r1_10|b1_10
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (cyc9 0 1 10 11 4 5 9 8 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (cyc9 0 1 10 11 4 5 9 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · rcases e2 G with r0_4|b0_4
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (cyc9 0 2 11 10 1 7 6 5 4 rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e50 G with r6_10|b6_10
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (cyc9 0 1 7 6 10 11 2 5 4 rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (cyc9 2 3 11 10 8 7 6 4 5 rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (cyc9 0 2 3 7 1 10 11 4 5 rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (cyc9 0 4 5 9 8 11 10 1 7 rfl r0_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (cyc9 0 1 7 9 5 4 10 11 2 rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · exact Or.inr (cyc9 3 5 4 6 7 9 8 10 11 rfl b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11))
                                  · exact Or.inr (cyc9 2 3 7 6 5 4 10 11 8 rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
                              · exact Or.inr (cyc9 1 4 5 3 11 10 6 7 8 rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_1 G b1_8))
                          · exact Or.inr (cyc9 0 1 8 2 3 9 6 4 5 rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (cyc9 0 1 8 2 3 5 4 6 7 rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 0 1 8 7 6 9 3 5 4 rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (cyc9 1 8 7 6 4 5 3 11 10 rfl b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e32 G with r3_8|b3_8
      · rcases e18 G with r1_10|b1_10
        · rcases e22 G with r2_6|b2_6
          · rcases e31 G with r3_7|b3_7
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (cyc9 0 1 7 6 2 3 8 9 5 rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (cyc9 1 9 8 3 7 6 2 11 10 rfl r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e54 G with r7_10|b7_10
                  · rcases e24 G with r2_8|b2_8
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (cyc9 0 1 7 6 5 9 8 3 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 0 1 9 8 10 11 4 6 5 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_5 G b5_6) (b5_0 G b0_5))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (cyc9 0 1 10 7 5 9 8 3 2 rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 2 3 5 7 6 4 11 10 8 rfl (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                  · exact Or.inr (cyc9 0 1 9 6 7 10 11 4 5 rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (cyc9 3 5 4 11 10 8 9 6 7 rfl b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7))
          · exact Or.inr (cyc9 2 3 5 4 11 10 8 9 6 rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (cyc9 0 1 7 4 5 9 8 3 2 rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (cyc9 0 1 7 6 5 9 8 3 2 rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e1 G with r0_3|b0_3
              · rcases e10 G with r1_2|b1_2
                · rcases e2 G with r0_4|b0_4
                  · rcases e22 G with r2_6|b2_6
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (cyc9 0 4 5 9 8 3 2 1 7 rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_1 G r1_2) r1_7 (r7_0 G r0_7))
                      · exact Or.inr (cyc9 0 1 10 8 9 6 5 4 7 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_7 (b7_0 G b0_7))
                    · exact Or.inr (cyc9 2 3 5 4 11 10 8 9 6 rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (cyc9 0 1 2 11 10 5 9 8 3 rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (cyc9 0 1 7 6 11 2 9 8 3 rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (cyc9 0 1 7 10 11 2 9 8 3 rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e6 G with r0_8|b0_8
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (cyc9 0 3 2 6 7 1 5 9 8 rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (cyc9 0 1 5 6 9 8 10 11 4 rfl (b0_1 G) b1_5 b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                  · exact Or.inr (cyc9 0 1 10 5 3 2 6 7 4 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                · exact Or.inr (cyc9 0 1 10 5 4 7 6 9 8 rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (cyc9 0 1 10 7 6 9 3 5 4 rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (cyc9 2 3 5 4 7 6 11 10 8 rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                      · exact Or.inr (cyc9 0 1 10 8 9 2 3 5 4 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (cyc9 1 2 3 5 4 6 9 8 10 rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_1 G b1_10))
              · exact Or.inr (cyc9 0 1 10 8 9 6 4 5 3 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
      · rcases e54 G with r7_10|b7_10
        · rcases e6 G with r0_8|b0_8
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (cyc9 0 1 7 10 11 2 5 9 8 rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (cyc9 0 2 11 10 7 4 5 9 8 rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (cyc9 0 2 11 10 7 6 5 9 8 rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (cyc9 2 3 8 10 11 4 7 6 5 rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5))
          · rcases e10 G with r1_2|b1_2
            · rcases e33 G with r3_9|b3_9
              · rcases e37 G with r4_7|b4_7
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (cyc9 0 1 10 7 4 5 9 3 2 rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (cyc9 0 1 6 7 4 5 9 3 2 rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 1 6 9 8 3 5 4 11 10 rfl b1_6 b6_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (cyc9 0 1 7 10 11 5 9 3 2 rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (cyc9 0 1 7 10 4 5 9 3 2 rfl (r0_1 G) r1_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 3 5 11 10 4 7 6 9 8 rfl b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8))
              · rcases e52 G with r7_8|b7_8
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (cyc9 1 2 11 10 7 8 9 5 4 rfl r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (cyc9 0 1 2 11 10 7 8 9 5 rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · exact Or.inr (cyc9 0 1 4 11 10 8 9 3 5 rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_0 G b0_5))
                · exact Or.inr (cyc9 3 5 4 11 10 8 7 6 9 rfl b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9))
            · exact Or.inr (cyc9 0 1 2 3 5 4 6 9 8 rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (cyc9 3 5 4 11 10 7 6 9 8 rfl b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8))
  · exact Or.inr (cyc9 2 3 5 4 6 9 8 10 11 rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))

theorem b99_77 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r4_11 : G.red 4 11) (r0_8 : G.red 0 8) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (cyc9 0 2 3 10 11 4 5 9 8 rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
  · rcases e19 G with r1_11|b1_11
    · rcases e21 G with r2_5|b2_5
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (cyc9 0 1 11 4 5 2 3 9 8 rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e22 G with r2_6|b2_6
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (cyc9 0 1 11 7 6 2 5 9 8 rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e29 G with r3_5|b3_5
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (cyc9 0 1 11 4 2 3 5 9 8 rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (cyc9 2 3 9 8 10 11 7 6 4 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
              · exact Or.inr (cyc9 3 5 4 6 7 11 10 8 9 rfl b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9))
          · rcases e55 G with r7_11|b7_11
            · rcases e8 G with r0_10|b0_10
              · rcases e44 G with r5_8|b5_8
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (cyc9 0 1 11 7 6 3 2 5 8 rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_0 G r0_8))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (cyc9 0 1 11 7 3 2 5 8 9 rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (cyc9 0 1 11 7 6 8 9 5 2 rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (cyc9 0 2 3 1 9 5 4 11 10 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (cyc9 0 1 9 6 7 11 4 5 2 rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (cyc9 0 1 9 5 2 3 4 11 10 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (cyc9 0 2 5 4 10 11 1 9 8 rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (cyc9 0 3 2 5 4 11 1 9 8 rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (cyc9 0 1 7 6 4 10 8 9 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                              · exact Or.inr (cyc9 1 3 9 8 10 5 4 6 7 rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (cyc9 0 1 11 10 4 2 5 8 9 rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (cyc9 1 7 6 4 2 3 10 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (cyc9 0 1 11 4 3 2 5 8 9 rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (cyc9 1 7 6 2 3 4 10 8 9 rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (cyc9 0 1 7 6 2 3 10 8 9 rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e1 G with r0_3|b0_3
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (cyc9 0 3 2 1 11 4 5 9 8 rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (cyc9 1 2 3 9 8 5 4 6 7 rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (cyc9 0 1 7 6 4 5 8 9 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
              · exact Or.inr (cyc9 0 1 7 6 2 3 9 8 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (cyc9 0 1 11 4 3 2 5 9 8 rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (cyc9 0 2 3 1 11 4 5 9 8 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e44 G with r5_8|b5_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (cyc9 0 1 11 4 5 8 9 6 7 rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (cyc9 0 1 11 10 6 9 8 5 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (cyc9 0 1 11 4 7 6 9 8 5 rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                            · exact Or.inr (cyc9 2 3 9 8 10 11 7 4 6 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) b4_6 (b6_2 G b2_6))
                          · exact Or.inr (cyc9 0 1 3 9 8 10 6 4 5 rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (cyc9 1 3 2 6 9 8 10 11 7 rfl b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                  · exact Or.inr (cyc9 2 3 4 5 8 10 11 7 6 rfl (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
      · rcases e53 G with r7_9|b7_9
        · rcases e8 G with r0_10|b0_10
          · rcases e16 G with r1_8|b1_8
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (cyc9 0 1 11 4 5 9 7 3 2 rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e51 G with r6_11|b6_11
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (cyc9 0 1 8 9 5 4 11 6 2 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (cyc9 0 1 11 6 7 9 5 3 2 rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (cyc9 0 1 8 4 9 7 6 11 10 rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (cyc9 0 1 5 4 9 7 6 11 10 rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (cyc9 1 5 4 8 10 3 2 6 7 rfl b1_5 (b5_4 G) b4_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (cyc9 2 5 4 9 8 10 3 7 6 rfl b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6))
                · rcases e33 G with r3_9|b3_9
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (cyc9 0 2 3 9 8 1 11 4 5 rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (cyc9 0 1 7 3 10 11 6 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (cyc9 2 3 9 8 10 11 6 4 5 rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (cyc9 1 7 6 4 5 2 3 10 8 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_1 G b1_8))
          · exact Or.inr (cyc9 0 1 7 6 4 5 2 3 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
        · exact Or.inr (cyc9 2 3 10 8 9 7 6 4 5 rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
    · rcases e22 G with r2_6|b2_6
      · rcases e29 G with r3_5|b3_5
        · rcases e39 G with r4_9|b4_9
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (cyc9 0 2 6 7 10 11 4 9 8 rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e1 G with r0_3|b0_3
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (cyc9 0 2 6 7 11 4 5 9 8 rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e10 G with r1_2|b1_2
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (cyc9 0 1 10 11 4 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (cyc9 0 1 2 6 7 9 4 5 3 rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (cyc9 0 1 2 3 5 11 4 9 8 rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (cyc9 1 10 8 9 7 6 4 5 11 rfl b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_1 G b1_11))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (cyc9 0 2 3 5 10 11 4 9 8 rfl r0_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (cyc9 1 2 3 10 5 4 6 7 11 rfl b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_1 G b1_11))
              · rcases e53 G with r7_9|b7_9
                · rcases e47 G with r5_11|b5_11
                  · rcases e44 G with r5_8|b5_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (cyc9 0 2 6 10 11 4 5 9 8 rfl r0_2 r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (cyc9 0 2 3 5 4 11 7 9 8 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (cyc9 0 1 5 3 2 6 7 9 8 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (cyc9 0 1 5 4 6 7 11 10 3 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                    · exact Or.inr (cyc9 0 1 7 6 4 5 8 10 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_0 G b0_3))
                  · exact Or.inr (cyc9 0 1 7 6 4 5 11 10 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                · rcases e51 G with r6_11|b6_11
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (cyc9 0 2 3 5 10 11 4 9 8 rfl r0_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (cyc9 0 1 8 9 5 4 11 6 2 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 1 8 9 7 6 4 5 10 11 rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (cyc9 0 1 11 6 7 9 8 10 3 rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_0 G b0_3))
          · rcases e5 G with r0_7|b0_7
            · rcases e10 G with r1_2|b1_2
              · rcases e32 G with r3_8|b3_8
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (cyc9 0 2 3 5 4 11 10 6 7 rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (cyc9 0 2 3 8 9 5 4 11 7 rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (cyc9 0 4 5 9 8 3 2 6 7 rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (cyc9 0 1 11 7 6 10 8 9 4 rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                · exact Or.inr (cyc9 1 7 6 4 9 8 3 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (cyc9 1 2 3 10 8 9 4 6 7 rfl b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (cyc9 0 1 11 10 8 9 4 6 7 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (cyc9 0 2 6 7 11 4 5 9 8 rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (cyc9 0 2 6 10 11 4 5 9 8 rfl r0_2 r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e10 G with r1_2|b1_2
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (cyc9 0 1 2 10 11 4 5 9 8 rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (cyc9 1 7 6 4 5 3 2 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (cyc9 1 2 3 5 4 6 10 11 7 rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
      · rcases e33 G with r3_9|b3_9
        · rcases e13 G with r1_5|b1_5
          · rcases e49 G with r6_9|b6_9
            · rcases e43 G with r5_7|b5_7
              · rcases e59 G with r9_11|b9_11
                · rcases e21 G with r2_5|b2_5
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (cyc9 0 1 5 4 11 10 6 9 8 rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (cyc9 0 1 5 4 11 9 8 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (cyc9 0 1 5 7 10 11 9 3 2 rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (cyc9 0 1 5 7 6 9 3 2 4 rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · exact Or.inr (cyc9 1 7 6 4 2 3 8 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (cyc9 0 1 11 10 8 3 2 6 4 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (cyc9 1 7 6 4 5 2 3 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (cyc9 1 7 6 2 3 10 8 9 11 rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_1 G b1_11))
              · exact Or.inr (cyc9 1 7 5 4 6 2 3 10 11 rfl b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (cyc9 0 1 5 4 11 2 3 9 8 rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (cyc9 1 7 6 9 8 10 3 2 11 rfl b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_1 G b1_11))
          · rcases e55 G with r7_11|b7_11
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (cyc9 0 2 3 9 5 4 11 7 6 rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (cyc9 0 2 3 7 11 4 5 9 8 rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e26 G with r2_10|b2_10
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (cyc9 0 2 10 11 7 4 5 9 8 rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (cyc9 1 5 4 7 6 2 3 10 11 rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (cyc9 1 5 4 6 7 3 2 10 11 rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (cyc9 1 5 4 6 2 3 10 11 7 rfl b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
        · exact Or.inr (cyc9 1 7 6 2 3 9 8 10 11 rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))

theorem b99_78 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r4_11 : G.red 4 11) (b0_8 : G.blue 0 8) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e19 G with r1_11|b1_11
    · exact Or.inl (cyc9 0 1 11 4 5 9 8 3 2 rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (cyc9 0 2 3 8 9 5 4 11 10 rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e47 G with r5_11|b5_11
        · rcases e26 G with r2_10|b2_10
          · rcases e39 G with r4_9|b4_9
            · rcases e3 G with r0_5|b0_5
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (cyc9 0 1 3 2 10 11 4 9 5 rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e49 G with r6_9|b6_9
                  · rcases e44 G with r5_8|b5_8
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (cyc9 0 2 3 8 9 6 7 11 5 rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (cyc9 2 3 8 5 4 9 6 7 10 rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (cyc9 2 6 9 8 3 4 5 11 10 rfl r2_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                            · exact Or.inr (cyc9 0 1 3 4 6 7 11 10 8 rfl (b0_1 G) b1_3 b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · exact Or.inr (cyc9 0 1 3 2 6 7 11 10 8 rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 8 5 4 6 7 1 11 10 rfl b0_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (cyc9 2 7 3 8 9 4 5 11 10 rfl r2_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                      · exact Or.inr (cyc9 0 8 9 6 7 3 1 11 10 rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (cyc9 0 1 3 2 7 6 9 8 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 5 4 6 7 1 11 10 8 rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 8 9 4 6 7 1 11 10 rfl b0_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (cyc9 0 1 4 11 5 9 8 3 2 rfl (r0_1 G) r1_4 r4_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e29 G with r3_5|b3_5
              · rcases e53 G with r7_9|b7_9
                · rcases e22 G with r2_6|b2_6
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (cyc9 2 3 8 9 5 4 11 7 6 rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (cyc9 2 3 5 4 11 10 9 7 6 rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                      · exact Or.inr (cyc9 0 1 4 6 7 11 10 9 8 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e51 G with r6_11|b6_11
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (cyc9 0 2 3 8 9 7 6 11 5 rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_0 G r0_5))
                        · exact Or.inr (cyc9 0 5 4 6 7 1 11 10 8 rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (cyc9 0 1 5 11 4 9 8 3 2 rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (cyc9 0 2 3 8 9 4 11 10 7 rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 7 6 4 5 1 11 10 8 rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e28 G with r3_4|b3_4
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (cyc9 0 1 10 11 4 3 8 9 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (cyc9 0 1 9 8 5 11 4 3 2 rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (cyc9 0 8 9 1 5 4 6 7 10 rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                  · exact Or.inr (cyc9 0 1 7 10 11 6 4 5 8 rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                                · exact Or.inr (cyc9 0 1 4 3 2 6 7 10 8 rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                              · exact Or.inr (cyc9 0 1 4 6 7 10 2 9 8 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (cyc9 0 1 11 10 2 6 4 9 8 rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 1 4 6 2 3 9 8 10 rfl (b0_1 G) b1_4 b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (cyc9 0 8 9 7 6 4 1 11 10 rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_1 G b1_4) b1_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (cyc9 0 1 7 6 4 5 3 2 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
        · exact Or.inr (cyc9 0 1 7 6 4 5 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
  · rcases e21 G with r2_5|b2_5
    · rcases e18 G with r1_10|b1_10
      · rcases e51 G with r6_11|b6_11
        · rcases e29 G with r3_5|b3_5
          · rcases e20 G with r2_4|b2_4
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (cyc9 0 1 10 11 6 7 3 5 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (cyc9 0 1 10 11 6 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (cyc9 0 1 10 11 6 7 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (cyc9 0 1 10 11 6 2 4 5 3 rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · exact Or.inr (cyc9 0 1 7 5 4 6 2 3 8 rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 1 7 5 4 6 9 8 3 rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
            · rcases e7 G with r0_9|b0_9
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (cyc9 0 1 10 11 6 7 9 5 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e34 G with r3_10|b3_10
                  · rcases e19 G with r1_11|b1_11
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (cyc9 0 1 11 6 7 8 9 5 2 rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (cyc9 0 1 10 11 4 5 2 3 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                        · exact Or.inr (cyc9 0 1 7 6 4 2 3 9 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (cyc9 1 7 6 4 2 3 8 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (cyc9 0 1 7 6 4 2 3 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (cyc9 0 1 7 6 4 2 3 8 9 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e7 G with r0_9|b0_9
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (cyc9 0 1 10 11 4 5 2 3 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
              · exact Or.inr (cyc9 0 1 7 6 4 5 3 9 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 1 7 6 4 5 3 8 9 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (cyc9 0 1 10 11 4 5 9 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (cyc9 0 1 10 11 4 5 9 8 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e29 G with r3_5|b3_5
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (cyc9 0 1 10 11 4 9 5 3 2 rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (cyc9 0 1 7 6 4 9 3 2 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_0 G b0_8))
              · exact Or.inr (cyc9 0 1 7 6 4 5 3 2 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_0 G b0_8))
      · rcases e47 G with r5_11|b5_11
        · rcases e34 G with r3_10|b3_10
          · rcases e22 G with r2_6|b2_6
            · rcases e39 G with r4_9|b4_9
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (cyc9 2 3 10 11 4 5 9 7 6 rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (cyc9 0 1 5 9 4 11 10 3 2 rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (cyc9 2 5 4 9 3 10 11 7 6 rfl r2_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                      · exact Or.inr (cyc9 0 1 5 4 6 7 9 3 8 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) b3_8 (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 1 5 4 6 7 11 10 8 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · rcases e55 G with r7_11|b7_11
                · rcases e3 G with r0_5|b0_5
                  · rcases e59 G with r9_11|b9_11
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (cyc9 0 1 8 9 5 11 7 6 2 rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (cyc9 0 1 6 2 3 10 11 4 5 rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (cyc9 0 2 6 7 3 10 11 4 5 rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (cyc9 2 3 10 4 5 9 11 7 6 rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (cyc9 0 2 8 9 5 4 11 7 6 rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (cyc9 0 1 10 4 6 7 3 2 8 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                              · exact Or.inr (cyc9 0 1 10 4 9 8 3 7 6 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (cyc9 0 1 7 6 4 9 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (cyc9 2 3 10 11 4 5 9 7 6 rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                    · exact Or.inr (cyc9 0 1 10 8 9 7 6 4 5 rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (cyc9 0 1 10 11 7 6 4 9 8 rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (cyc9 0 1 9 5 4 11 10 3 2 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e55 G with r7_11|b7_11
                · rcases e3 G with r0_5|b0_5
                  · rcases e33 G with r3_9|b3_9
                    · rcases e40 G with r4_10|b4_10
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (cyc9 0 1 6 7 11 4 10 3 2 rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (cyc9 0 2 3 9 7 11 10 4 5 rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (cyc9 0 1 11 10 4 5 9 3 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (cyc9 1 9 7 6 2 3 8 10 11 rfl b1_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (cyc9 0 2 3 10 11 4 7 6 5 rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                          · exact Or.inr (cyc9 0 1 10 4 5 6 2 3 8 rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
                        · exact Or.inr (cyc9 0 1 10 4 7 6 2 3 8 rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e54 G with r7_10|b7_10
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (cyc9 0 1 5 2 3 10 11 7 6 rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (cyc9 0 1 5 4 6 2 3 9 8 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (cyc9 0 1 9 3 2 6 7 10 8 rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (cyc9 0 2 3 10 11 7 8 9 5 rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (cyc9 0 2 3 10 11 4 8 9 5 rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e29 G with r3_5|b3_5
                              · rcases e27 G with r2_11|b2_11
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (cyc9 0 1 5 4 11 7 10 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (cyc9 0 1 5 4 6 2 3 9 8 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (cyc9 0 1 7 10 8 9 3 2 6 rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
                                · exact Or.inr (cyc9 0 1 10 11 2 3 8 4 6 rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_4 G b4_8) b4_6 (b6_0 G b0_6))
                              · exact Or.inr (cyc9 0 1 7 6 2 3 5 4 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_0 G b0_8))
                          · exact Or.inr (cyc9 0 1 7 6 2 3 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (cyc9 0 1 9 8 3 2 6 4 5 rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (cyc9 0 1 10 11 7 6 2 3 8 rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
          · rcases e20 G with r2_4|b2_4
            · rcases e31 G with r3_7|b3_7
              · rcases e49 G with r6_9|b6_9
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (cyc9 2 3 7 6 9 5 10 11 4 rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                  · exact Or.inr (cyc9 0 1 7 6 4 5 10 3 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) b3_8 (b8_0 G b0_8))
                · rcases e51 G with r6_11|b6_11
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (cyc9 0 1 5 4 11 6 7 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (cyc9 0 2 3 7 9 5 4 11 10 rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (cyc9 1 5 4 6 7 9 8 3 10 rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_1 G b1_10))
                      · exact Or.inr (cyc9 0 1 5 4 6 9 8 3 10 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_0 G b0_10))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (cyc9 0 2 3 7 10 11 4 5 9 rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · exact Or.inr (cyc9 0 1 7 6 11 10 3 8 9 rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e10 G with r1_2|b1_2
                        · rcases e9 G with r0_11|b0_11
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (cyc9 0 1 2 6 7 3 5 4 11 rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                            · exact Or.inr (cyc9 0 1 7 10 3 2 6 9 8 rfl (b0_1 G) b1_7 b7_10 (b10_3 G b3_10) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (cyc9 0 1 7 6 9 8 3 10 11 rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (cyc9 0 1 2 3 10 7 6 9 8 rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (cyc9 0 1 7 6 4 5 3 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
              · rcases e46 G with r5_10|b5_10
                · rcases e17 G with r1_9|b1_9
                  · rcases e51 G with r6_11|b6_11
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (cyc9 0 1 9 8 5 10 11 4 2 rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 0 1 10 3 7 6 4 5 8 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (cyc9 0 1 9 8 5 10 11 4 2 rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 0 1 10 3 7 6 4 5 8 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e5 G with r0_7|b0_7
                      · rcases e49 G with r6_9|b6_9
                        · rcases e13 G with r1_5|b1_5
                          · rcases e44 G with r5_8|b5_8
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (cyc9 0 1 5 8 9 4 11 6 7 rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (cyc9 0 1 10 3 7 6 4 9 8 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (cyc9 0 1 10 3 7 6 4 5 8 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                          · exact Or.inr (cyc9 0 1 5 4 6 7 3 10 8 rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (cyc9 0 2 8 9 5 4 11 6 7 rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (cyc9 0 1 4 2 3 5 11 6 7 rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (cyc9 0 2 3 5 9 8 11 6 7 rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (cyc9 0 1 4 6 7 3 10 11 8 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                            · exact Or.inr (cyc9 0 1 7 3 5 4 6 9 8 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e22 G with r2_6|b2_6
                          · rcases e38 G with r4_8|b4_8
                            · rcases e9 G with r0_11|b0_11
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (cyc9 0 2 3 5 9 8 4 10 11 rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (cyc9 0 1 9 8 3 10 4 6 7 rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (cyc9 2 3 5 10 11 4 8 9 6 rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                · exact Or.inr (cyc9 0 1 7 6 9 8 3 10 11 rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e39 G with r4_9|b4_9
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (cyc9 0 1 11 4 9 8 5 3 2 rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (cyc9 0 1 10 3 7 6 4 5 8 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                                · exact Or.inr (cyc9 0 1 10 3 7 6 4 9 8 rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (cyc9 0 1 11 10 3 7 6 4 8 rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_0 G b0_8))
                          · exact Or.inr (cyc9 0 1 9 8 10 3 2 6 7 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 1 7 6 4 5 3 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e33 G with r3_9|b3_9
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (cyc9 0 1 4 11 10 5 9 3 2 rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e55 G with r7_11|b7_11
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (cyc9 0 2 3 9 6 7 11 4 5 rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (cyc9 0 1 7 3 10 11 6 9 8 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (cyc9 0 1 4 6 7 11 10 3 8 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_0 G b0_8))
                        · exact Or.inr (cyc9 0 1 7 6 11 10 3 9 8 rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (cyc9 0 1 7 3 10 11 6 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (cyc9 0 1 7 6 4 5 10 3 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) b3_8 (b8_0 G b0_8))
            · exact Or.inr (cyc9 0 1 7 6 4 2 3 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (cyc9 0 1 7 6 4 5 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
    · exact Or.inr (cyc9 0 1 7 6 4 5 2 3 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))

theorem b99_79 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e17 G with r1_9|b1_9
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (cyc9 0 1 9 8 5 6 7 3 2 rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
      · rcases e9 G with r0_11|b0_11
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (cyc9 0 9 5 6 7 3 2 10 11 rfl r0_9 (r9_5 G r5_9) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e11 G with r1_3|b1_3
            · rcases e53 G with r7_9|b7_9
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (cyc9 0 1 3 7 6 5 4 10 11 rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (cyc9 0 2 3 1 9 7 6 10 11 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (cyc9 0 1 2 3 7 6 5 9 8 rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (cyc9 0 1 3 4 5 6 7 9 8 rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (cyc9 1 2 3 4 5 8 10 6 7 rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (cyc9 0 1 3 4 5 9 7 6 2 rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 0 1 7 6 4 3 2 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (cyc9 0 1 7 6 2 10 4 5 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
              · rcases e32 G with r3_8|b3_8
                · rcases e8 G with r0_10|b0_10
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (cyc9 0 1 3 8 9 5 6 11 10 rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (cyc9 0 1 9 8 3 7 6 5 4 rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (cyc9 0 1 7 6 11 10 8 5 4 rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (cyc9 0 1 7 9 8 5 4 11 10 rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (cyc9 2 3 8 9 7 6 4 11 10 rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10))
            · exact Or.inr (cyc9 1 3 2 10 8 5 4 6 7 rfl b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (cyc9 0 1 7 6 4 5 8 10 11 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e47 G with r5_11|b5_11
      · rcases e26 G with r2_10|b2_10
        · rcases e5 G with r0_7|b0_7
          · rcases e32 G with r3_8|b3_8
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (cyc9 0 1 10 2 3 7 6 5 9 rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (cyc9 0 2 3 8 9 5 11 6 7 rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (cyc9 0 7 6 5 11 10 2 8 9 rfl r0_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (cyc9 0 2 10 11 5 4 3 8 9 rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (cyc9 1 7 6 11 4 3 2 8 9 rfl b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
            · rcases e10 G with r1_2|b1_2
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (cyc9 0 1 2 3 10 11 5 6 7 rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (cyc9 1 7 6 4 11 10 3 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (cyc9 1 2 3 8 10 11 4 6 7 rfl b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_1 G b1_7))
          · exact Or.inr (cyc9 0 1 9 8 10 11 4 6 7 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e24 G with r2_8|b2_8
          · rcases e28 G with r3_4|b3_4
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (cyc9 0 7 6 5 4 3 2 8 9 rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (cyc9 0 1 9 8 10 11 4 6 7 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (cyc9 1 7 6 4 3 2 10 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (cyc9 1 7 6 4 11 10 2 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (cyc9 1 7 6 4 5 11 10 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
  · rcases e17 G with r1_9|b1_9
    · rcases e35 G with r3_11|b3_11
      · rcases e8 G with r0_10|b0_10
        · rcases e6 G with r0_8|b0_8
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (cyc9 0 1 9 5 4 7 3 11 10 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e49 G with r6_9|b6_9
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (cyc9 0 1 9 5 4 10 11 3 2 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e10 G with r1_2|b1_2
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (cyc9 0 1 2 3 7 6 9 5 10 rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (cyc9 0 1 2 11 3 7 6 9 8 rfl (r0_1 G) r1_2 r2_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (cyc9 0 1 8 9 6 7 3 11 10 rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (cyc9 0 2 8 9 6 7 3 11 10 rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (cyc9 1 7 6 4 5 10 11 2 8 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_1 G b1_8))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (cyc9 0 2 8 9 6 7 3 11 10 rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (cyc9 1 2 8 10 11 4 5 6 7 rfl b1_2 b2_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
              · rcases e24 G with r2_8|b2_8
                · rcases e19 G with r1_11|b1_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (cyc9 0 1 9 5 4 10 11 3 2 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (cyc9 0 1 11 3 4 5 9 8 2 rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (cyc9 0 1 11 3 2 8 9 5 4 rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (cyc9 0 1 7 6 9 8 10 11 4 rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · exact Or.inr (cyc9 2 3 4 11 10 8 9 6 5 rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_2 G b2_5))
                  · exact Or.inr (cyc9 1 7 4 5 6 9 8 10 11 rfl b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e28 G with r3_4|b3_4
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (cyc9 0 2 3 4 5 9 1 11 10 rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (cyc9 1 7 4 5 6 9 8 10 11 rfl b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (cyc9 0 1 9 5 10 11 3 7 6 rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (cyc9 0 1 7 4 3 2 8 9 6 rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                    · exact Or.inr (cyc9 2 3 4 11 10 5 6 9 8 rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_6 b6_9 (b9_8 G) (b8_2 G b2_8))
          · exact Or.inr (cyc9 0 1 7 6 5 4 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · rcases e57 G with r8_11|b8_11
          · rcases e21 G with r2_5|b2_5
            · rcases e39 G with r4_9|b4_9
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (cyc9 0 1 6 7 3 2 5 4 9 rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (cyc9 0 1 9 4 5 2 3 11 8 rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_0 G r0_8))
                  · exact Or.inr (cyc9 0 1 7 6 5 4 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (cyc9 0 1 7 6 5 4 9 8 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (cyc9 0 1 9 8 11 3 7 6 2 rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · exact Or.inr (cyc9 0 1 7 6 2 5 4 11 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (cyc9 0 1 7 6 5 4 11 8 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) b8_10 (b10_0 G b0_10))
      · rcases e48 G with r6_8|b6_8
        · rcases e21 G with r2_5|b2_5
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (cyc9 0 1 9 5 2 3 7 6 8 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
            · exact Or.inr (cyc9 0 1 7 6 5 4 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (cyc9 0 2 3 7 6 8 9 5 4 rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · exact Or.inr (cyc9 0 1 7 6 5 2 3 11 4 rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_0 G b0_4))
        · rcases e40 G with r4_10|b4_10
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (cyc9 0 1 9 5 4 10 7 3 2 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e24 G with r2_8|b2_8
              · rcases e9 G with r0_11|b0_11
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (cyc9 0 2 3 1 9 5 4 10 11 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (cyc9 0 9 8 2 3 5 4 10 11 rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (cyc9 1 3 5 4 11 10 8 6 7 rfl b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                · rcases e37 G with r4_7|b4_7
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (cyc9 0 1 5 4 7 3 2 8 9 rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (cyc9 0 1 9 11 10 4 7 3 2 rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (cyc9 0 1 5 6 7 10 8 9 11 rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (cyc9 0 1 7 4 5 6 8 10 11 rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (cyc9 2 3 11 4 5 6 7 10 8 rfl (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8))
          · rcases e10 G with r1_2|b1_2
            · rcases e47 G with r5_11|b5_11
              · rcases e8 G with r0_10|b0_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (cyc9 0 1 2 3 7 9 5 11 10 rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (cyc9 0 9 1 2 3 4 5 11 10 rfl r0_9 (r9_1 G r1_9) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (cyc9 3 4 5 6 7 9 8 10 11 rfl b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11))
                · rcases e52 G with r7_8|b7_8
                  · rcases e20 G with r2_4|b2_4
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (cyc9 0 1 2 4 5 3 7 8 9 rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (cyc9 0 1 7 6 4 5 3 11 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (cyc9 0 1 7 6 4 2 3 11 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (cyc9 0 1 7 8 6 5 4 11 10 rfl (b0_1 G) b1_7 b7_8 (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e6 G with r0_8|b0_8
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (cyc9 0 1 2 3 7 4 5 9 8 rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e9 G with r0_11|b0_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (cyc9 0 2 3 7 6 9 1 10 11 rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (cyc9 0 8 9 5 4 2 1 10 11 rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (cyc9 2 3 11 10 8 9 6 5 4 rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (cyc9 0 1 2 6 7 3 4 5 9 rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                            · exact Or.inr (cyc9 1 7 4 5 6 2 3 11 10 rfl b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e21 G with r2_5|b2_5
                              · rcases e49 G with r6_9|b6_9
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (cyc9 0 1 2 3 7 6 9 5 4 rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (cyc9 0 1 7 6 8 10 11 3 4 rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_0 G b0_4))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (cyc9 0 1 4 5 9 2 3 7 6 rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (cyc9 0 1 7 4 5 11 10 8 6 rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_0 G b0_6))
                                    · exact Or.inr (cyc9 1 4 3 11 10 8 9 6 7 rfl b1_4 (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (cyc9 1 7 6 5 4 3 2 8 10 rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_1 G b1_10))
                              · exact Or.inr (cyc9 1 7 6 4 3 2 5 11 10 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (cyc9 0 1 7 6 5 4 10 11 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (cyc9 0 1 7 4 5 6 8 10 11 rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (cyc9 2 3 11 5 4 7 6 8 9 rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (cyc9 0 1 7 6 4 5 11 10 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · exact Or.inr (cyc9 1 2 3 11 10 4 5 6 7 rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
    · exact Or.inr (cyc9 1 7 6 5 4 11 10 8 9 rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))

theorem b99_80 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (b3_7 : G.blue 3 7) (r2_9 : G.red 2 9) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e26 G with r2_10|b2_10
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (cyc9 0 1 11 10 2 3 8 5 9 rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_5 G r5_8) r5_9 (r9_0 G r0_9))
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (cyc9 0 1 11 10 2 3 8 9 5 rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
        · exact Or.inr (cyc9 0 1 7 6 4 11 10 8 5 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (cyc9 0 1 11 10 5 9 8 3 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e51 G with r6_11|b6_11
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (cyc9 0 1 11 6 7 9 8 3 2 rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (cyc9 0 1 11 6 5 9 8 3 2 rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e2 G with r0_4|b0_4
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (cyc9 0 1 11 6 3 2 9 5 4 rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (cyc9 3 6 5 4 11 10 8 9 7 rfl b3_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7))
              · rcases e11 G with r1_3|b1_3
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (cyc9 0 1 11 6 7 8 3 2 9 rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e48 G with r6_8|b6_8
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (cyc9 0 1 10 11 6 8 3 2 9 rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · exact Or.inr (cyc9 0 1 10 2 3 7 6 5 4 rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (cyc9 2 3 7 8 6 5 4 11 10 rfl (b2_3 G) b3_7 b7_8 (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (cyc9 0 1 7 3 9 8 10 5 4 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (cyc9 0 1 3 7 6 5 10 11 4 rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
        · rcases e2 G with r0_4|b0_4
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (cyc9 0 1 11 8 3 2 9 5 4 rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · rcases e48 G with r6_8|b6_8
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (cyc9 0 2 3 8 6 7 9 5 4 rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (cyc9 2 3 7 9 8 11 4 5 10 rfl (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_2 G b2_10))
              · exact Or.inr (cyc9 2 3 7 6 8 11 4 5 10 rfl (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_2 G b2_10))
          · exact Or.inr (cyc9 0 1 7 3 2 10 11 6 4 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_0 G b0_4))
  · rcases e34 G with r3_10|b3_10
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (cyc9 0 1 11 10 3 2 9 5 4 rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (cyc9 0 1 11 10 3 2 4 5 9 rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e49 G with r6_9|b6_9
          · rcases e55 G with r7_11|b7_11
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (cyc9 0 2 3 10 11 7 6 9 5 rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
              · exact Or.inr (cyc9 0 1 7 3 8 10 11 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (cyc9 0 1 7 11 10 8 3 2 4 rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
          · exact Or.inr (cyc9 0 1 7 6 9 8 3 2 4 rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
    · rcases e3 G with r0_5|b0_5
      · rcases e42 G with r5_6|b5_6
        · rcases e23 G with r2_7|b2_7
          · rcases e6 G with r0_8|b0_8
            · rcases e1 G with r0_3|b0_3
              · rcases e17 G with r1_9|b1_9
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (cyc9 0 1 11 10 6 5 9 2 3 rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (cyc9 0 1 11 10 4 5 6 7 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (cyc9 0 1 11 9 5 6 7 2 3 rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (cyc9 0 1 11 5 6 7 2 9 8 rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (cyc9 3 7 6 4 5 11 9 8 10 rfl b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10))
                · exact Or.inr (cyc9 1 7 6 4 11 10 3 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (cyc9 0 1 7 6 4 11 10 8 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_0 G b0_3))
            · exact Or.inr (cyc9 0 1 7 6 4 11 10 3 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_0 G b0_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (cyc9 0 1 11 10 5 4 8 9 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (cyc9 0 1 11 6 5 4 8 9 2 rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · exact Or.inr (cyc9 2 3 8 10 5 4 11 6 7 rfl (b2_3 G) b3_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
            · rcases e50 G with r6_10|b6_10
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (cyc9 0 1 11 10 6 7 5 9 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (cyc9 0 1 11 10 6 3 2 9 5 rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (cyc9 0 1 3 2 9 5 6 10 11 rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e17 G with r1_9|b1_9
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (cyc9 0 1 11 10 6 5 9 8 2 rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (cyc9 1 3 2 8 10 11 4 5 7 rfl b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_1 G b1_7))
                          · exact Or.inr (cyc9 1 3 7 5 4 11 10 8 9 rfl b1_3 b3_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (cyc9 0 1 3 2 7 5 4 8 10 rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_0 G b0_10))
                    · exact Or.inr (cyc9 0 1 7 5 4 6 3 10 11 rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e13 G with r1_5|b1_5
                · rcases e35 G with r3_11|b3_11
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (cyc9 0 1 11 3 2 9 7 6 5 rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (cyc9 0 1 11 3 2 9 8 6 5 rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_0 G r0_5))
                      · exact Or.inr (cyc9 2 3 10 11 4 6 8 9 7 rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e58 G with r9_10|b9_10
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (cyc9 0 3 2 9 10 11 1 5 4 rfl r0_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (cyc9 0 1 7 6 4 8 10 11 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (cyc9 2 3 8 9 10 11 4 6 7 rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (cyc9 0 1 7 2 3 8 10 11 4 rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                · exact Or.inr (cyc9 1 5 4 11 10 8 3 2 7 rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_1 G b1_7))
        · rcases e6 G with r0_8|b0_8
          · rcases e26 G with r2_10|b2_10
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (cyc9 0 1 11 10 2 4 5 9 8 rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e17 G with r1_9|b1_9
                · rcases e55 G with r7_11|b7_11
                  · rcases e49 G with r6_9|b6_9
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (cyc9 0 1 9 6 7 11 10 2 3 rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (cyc9 0 1 7 6 4 11 10 8 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_0 G b0_3))
                    · exact Or.inr (cyc9 2 3 7 6 9 8 10 11 4 rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
                  · exact Or.inr (cyc9 2 3 8 10 11 7 6 5 4 rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (cyc9 1 7 3 2 4 11 10 8 9 rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
            · rcases e17 G with r1_9|b1_9
              · rcases e46 G with r5_10|b5_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (cyc9 0 2 3 1 11 10 5 9 8 rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (cyc9 1 3 2 10 11 4 5 6 7 rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                · rcases e1 G with r0_3|b0_3
                  · rcases e53 G with r7_9|b7_9
                    · rcases e22 G with r2_6|b2_6
                      · rcases e11 G with r1_3|b1_3
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (cyc9 0 1 3 2 6 7 9 4 5 rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (cyc9 2 3 7 6 5 4 9 8 10 rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10))
                        · exact Or.inr (cyc9 1 3 2 10 11 4 5 6 7 rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e38 G with r4_8|b4_8
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (cyc9 0 5 4 8 9 2 3 1 11 rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_11 (r11_0 G r0_11))
                            · exact Or.inr (cyc9 1 3 2 10 11 4 5 6 7 rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (cyc9 0 1 10 11 6 7 9 2 3 rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (cyc9 1 7 3 2 6 5 4 11 10 rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e12 G with r1_4|b1_4
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (cyc9 0 3 2 8 9 5 4 1 11 rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_11 (r11_0 G r0_11))
                                  · exact Or.inr (cyc9 2 3 7 6 5 4 11 10 8 rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                                · exact Or.inr (cyc9 1 4 5 6 11 10 2 3 7 rfl b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_1 G b1_7))
                              · exact Or.inr (cyc9 2 3 7 6 4 8 9 11 10 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                        · exact Or.inr (cyc9 0 1 7 3 2 6 5 4 11 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
                    · exact Or.inr (cyc9 2 3 8 9 7 6 4 5 10 rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10))
                  · exact Or.inr (cyc9 0 1 7 6 4 5 10 2 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (cyc9 1 7 6 4 11 10 3 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (cyc9 0 1 7 6 4 11 10 3 8 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_0 G b0_8))
      · exact Or.inr (cyc9 0 1 7 3 8 10 11 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))

theorem b99_81 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (b3_7 : G.blue 3 7) (r2_9 : G.red 2 9) (b1_11 : G.blue 1 11) (r2_8 : G.red 2 8) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e11 G with r1_3|b1_3
    · rcases e8 G with r0_10|b0_10
      · rcases e49 G with r6_9|b6_9
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (cyc9 0 2 8 9 6 7 4 5 10 rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
          · rcases e44 G with r5_8|b5_8
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (cyc9 0 1 3 11 10 5 8 9 2 rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (cyc9 0 1 3 2 8 9 4 5 10 rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (cyc9 0 1 3 2 6 9 8 5 10 rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
                  · exact Or.inr (cyc9 2 3 11 10 8 9 4 7 6 rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_2 G b2_6))
            · rcases e27 G with r2_11|b2_11
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (cyc9 0 1 3 2 11 10 5 9 6 rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_6 G r6_9) (r6_0 G r0_6))
                · exact Or.inr (cyc9 0 1 11 10 8 5 4 7 6 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (cyc9 2 3 7 6 4 5 8 10 11 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e43 G with r5_7|b5_7
          · rcases e20 G with r2_4|b2_4
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (cyc9 0 1 3 6 7 5 4 2 9 rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
              · rcases e44 G with r5_8|b5_8
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (cyc9 0 1 3 11 10 5 4 2 9 rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (cyc9 0 1 3 2 8 9 5 7 6 rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (cyc9 0 1 7 3 11 10 8 9 6 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (cyc9 0 1 3 2 8 9 5 10 11 rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (cyc9 0 1 7 3 6 9 8 10 11 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (cyc9 2 3 7 6 9 8 10 11 4 rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
          · exact Or.inr (cyc9 1 7 5 4 6 9 8 10 11 rfl b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e27 G with r2_11|b2_11
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (cyc9 0 1 3 8 9 5 10 11 2 rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e2 G with r0_4|b0_4
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (cyc9 0 1 3 2 11 10 5 4 9 rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
              · exact Or.inr (cyc9 0 1 7 3 8 9 4 11 10 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (cyc9 0 1 11 10 8 3 7 6 4 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
        · rcases e12 G with r1_4|b1_4
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (cyc9 0 1 4 5 10 11 9 8 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · exact Or.inr (cyc9 0 1 7 3 2 11 9 8 10 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
          · exact Or.inr (cyc9 0 1 4 6 7 3 2 11 10 rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e48 G with r6_8|b6_8
      · rcases e43 G with r5_7|b5_7
        · rcases e8 G with r0_10|b0_10
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (cyc9 0 2 3 9 8 6 7 5 10 rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_0 G r0_10))
            · exact Or.inr (cyc9 1 3 9 8 10 11 4 6 7 rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_1 G b1_7))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (cyc9 0 2 11 10 5 7 6 8 9 rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (cyc9 0 2 3 4 5 7 6 8 9 rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (cyc9 0 1 7 6 4 3 2 11 10 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e5 G with r0_7|b0_7
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (cyc9 0 2 11 10 5 9 8 6 7 rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
            · rcases e39 G with r4_9|b4_9
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (cyc9 0 2 8 9 4 5 10 6 7 rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (cyc9 1 3 2 11 10 6 4 5 7 rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_1 G b1_7))
              · exact Or.inr (cyc9 1 3 7 5 4 9 8 10 11 rfl b1_3 b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e35 G with r3_11|b3_11
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (cyc9 0 1 8 2 3 11 10 5 9 rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
              · rcases e39 G with r4_9|b4_9
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (cyc9 0 2 3 11 10 5 9 8 6 rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · exact Or.inr (cyc9 0 1 8 10 11 4 5 7 6 rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (cyc9 0 1 11 10 8 9 4 5 7 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
            · rcases e39 G with r4_9|b4_9
              · rcases e14 G with r1_6|b1_6
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (cyc9 0 1 6 8 2 3 5 4 9 rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (cyc9 0 1 6 8 9 4 5 10 2 rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (cyc9 0 1 3 2 10 11 4 5 7 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                · rcases e26 G with r2_10|b2_10
                  · rcases e49 G with r6_9|b6_9
                    · rcases e16 G with r1_8|b1_8
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (cyc9 0 1 8 2 11 10 5 4 9 rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (cyc9 0 1 8 2 3 6 9 4 5 rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (cyc9 0 1 3 2 11 4 6 7 5 rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                          · exact Or.inr (cyc9 0 1 6 3 2 11 4 5 7 rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e28 G with r3_4|b3_4
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (cyc9 2 7 6 8 9 3 4 5 10 rfl r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_2 G r2_10))
                            · exact Or.inr (cyc9 1 3 2 7 5 4 11 10 8 rfl b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                          · exact Or.inr (cyc9 0 1 8 10 11 3 4 5 7 rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                        · exact Or.inr (cyc9 0 1 8 9 3 11 4 5 7 rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                    · exact Or.inr (cyc9 0 1 3 11 10 8 9 6 7 rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (cyc9 0 1 3 2 10 11 4 5 7 rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
              · exact Or.inr (cyc9 0 1 11 10 8 9 4 5 7 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
      · rcases e21 G with r2_5|b2_5
        · rcases e12 G with r1_4|b1_4
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (cyc9 0 1 4 5 10 11 9 8 2 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (cyc9 0 1 4 5 10 3 2 8 9 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e3 G with r0_5|b0_5
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (cyc9 0 1 4 5 10 11 2 8 9 rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (cyc9 0 1 4 5 2 8 9 7 6 rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (cyc9 2 3 10 8 9 7 6 4 11 rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_2 G b2_11))
                    · exact Or.inr (cyc9 0 1 7 3 2 11 9 8 6 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                · exact Or.inr (cyc9 0 1 3 10 8 9 11 4 5 rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · rcases e33 G with r3_9|b3_9
            · rcases e35 G with r3_11|b3_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (cyc9 0 2 8 9 3 11 10 5 4 rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (cyc9 0 1 3 7 6 8 10 11 4 rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · rcases e39 G with r4_9|b4_9
                · rcases e9 G with r0_11|b0_11
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (cyc9 0 1 2 3 9 4 5 10 11 rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (cyc9 1 2 3 7 6 8 10 11 4 rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_1 G b1_4))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e4 G with r0_6|b0_6
                      · rcases e43 G with r5_7|b5_7
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (cyc9 0 1 2 3 9 4 5 7 6 rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (cyc9 0 1 2 3 7 6 8 10 11 rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (cyc9 0 1 4 5 7 6 8 10 11 rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e20 G with r2_4|b2_4
                          · rcases e29 G with r3_5|b3_5
                            · rcases e27 G with r2_11|b2_11
                              · rcases e13 G with r1_5|b1_5
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (cyc9 0 1 6 7 5 3 2 4 9 rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (cyc9 0 1 5 2 11 10 6 7 9 rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                                        · rcases e17 G with r1_9|b1_9
                                          · exact Or.inl (cyc9 0 1 9 6 7 5 10 11 2 rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · exact Or.inr (cyc9 0 1 9 8 10 6 7 3 11 rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_0 G b0_11))
                                    · exact Or.inr (cyc9 0 1 4 5 7 6 8 10 11 rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (cyc9 0 1 3 7 6 9 8 10 11 rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (cyc9 1 3 7 6 8 10 11 4 5 rfl b1_3 b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                              · exact Or.inr (cyc9 0 1 7 3 2 11 10 8 6 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_0 G b0_6))
                            · exact Or.inr (cyc9 0 1 3 5 4 6 8 10 11 rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (cyc9 0 1 3 2 4 6 8 10 11 rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (cyc9 0 1 3 11 10 8 9 7 6 rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (cyc9 0 1 3 7 6 8 5 4 11 rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                · exact Or.inr (cyc9 1 3 7 6 4 9 8 10 11 rfl b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (cyc9 1 3 9 8 10 11 4 6 7 rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (cyc9 1 3 2 5 4 6 8 10 11 rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_1 G b1_11))
  · rcases e1 G with r0_3|b0_3
    · rcases e14 G with r1_6|b1_6
      · rcases e53 G with r7_9|b7_9
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (cyc9 0 1 6 7 9 5 4 2 3 rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (cyc9 0 1 6 7 9 5 8 2 3 rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · exact Or.inr (cyc9 1 7 3 2 4 5 8 10 11 rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e28 G with r3_4|b3_4
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (cyc9 0 1 6 8 2 3 4 5 9 rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
            · exact Or.inr (cyc9 1 7 9 8 6 4 5 10 11 rfl b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e22 G with r2_6|b2_6
            · rcases e57 G with r8_11|b8_11
              · rcases e2 G with r0_4|b0_4
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (cyc9 0 3 2 10 11 8 9 5 4 rfl r0_3 (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (cyc9 0 3 2 6 1 8 9 5 4 rfl r0_3 (r3_2 G) r2_6 (r6_1 G r1_6) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (cyc9 1 8 9 7 3 4 5 10 11 rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (cyc9 1 7 6 4 5 3 2 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (cyc9 0 1 11 10 8 9 7 3 4 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) b3_4 (b4_0 G b0_4))
              · rcases e2 G with r0_4|b0_4
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (cyc9 0 3 2 6 1 8 9 5 4 rfl r0_3 (r3_2 G) r2_6 (r6_1 G r1_6) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (cyc9 1 8 9 7 3 4 5 10 11 rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (cyc9 0 1 7 9 8 11 10 5 4 rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (cyc9 1 7 3 2 6 4 5 10 11 rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e53 G with r7_9|b7_9
        · rcases e42 G with r5_6|b5_6
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (cyc9 0 3 2 8 9 7 6 5 4 rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (cyc9 0 2 8 9 7 6 5 4 3 rfl r0_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
              · rcases e26 G with r2_10|b2_10
                · rcases e51 G with r6_11|b6_11
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (cyc9 0 1 9 5 6 11 10 2 3 rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (cyc9 1 6 7 3 4 5 10 8 9 rfl b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (cyc9 0 1 5 6 7 9 8 2 3 rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (cyc9 0 1 5 10 11 6 7 3 4 rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_0 G b0_4))
                    · exact Or.inr (cyc9 0 1 6 11 10 8 9 3 4 rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_4 (b4_0 G b0_4))
                · exact Or.inr (cyc9 0 1 6 7 3 2 10 5 4 rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · rcases e26 G with r2_10|b2_10
            · rcases e2 G with r0_4|b0_4
              · rcases e16 G with r1_8|b1_8
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (cyc9 0 1 8 2 6 7 9 5 4 rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (cyc9 1 7 3 2 6 4 5 10 11 rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (cyc9 0 3 11 10 2 8 9 5 4 rfl r0_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e4 G with r0_6|b0_6
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (cyc9 0 4 5 8 2 3 9 7 6 rfl r0_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (cyc9 0 1 2 3 4 5 9 7 6 rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (cyc9 1 6 7 3 4 5 8 10 11 rfl b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (cyc9 1 2 3 7 6 4 5 10 8 rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_1 G b1_8))
                      · exact Or.inr (cyc9 0 1 7 3 11 10 5 4 6 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (cyc9 1 6 4 5 10 11 3 9 8 rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_1 G b1_8))
              · rcases e33 G with r3_9|b3_9
                · rcases e32 G with r3_8|b3_8
                  · rcases e9 G with r0_11|b0_11
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (cyc9 0 3 8 9 5 4 2 10 11 rfl r0_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (cyc9 1 6 7 3 2 4 5 10 11 rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e20 G with r2_4|b2_4
                        · rcases e35 G with r3_11|b3_11
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (cyc9 0 1 9 5 4 2 10 11 3 rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · exact Or.inr (cyc9 0 4 5 6 1 9 8 10 11 rfl b0_4 (b4_5 G) b5_6 (b6_1 G b1_6) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (cyc9 0 1 6 7 3 11 10 5 4 rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (cyc9 0 1 7 3 2 4 5 10 11 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (cyc9 0 1 7 6 8 10 5 4 11 rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
                  · exact Or.inr (cyc9 0 1 6 7 3 8 10 5 4 rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (cyc9 0 1 7 3 9 8 10 5 4 rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (cyc9 1 6 5 4 11 10 2 3 7 rfl b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_1 G b1_7))
        · exact Or.inr (cyc9 1 6 7 9 8 10 5 4 11 rfl b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_1 G b1_11))
    · exact Or.inr (cyc9 0 1 11 10 5 4 6 7 3 rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))

theorem b99_82 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (b3_7 : G.blue 3 7) (r2_9 : G.red 2 9) (b1_11 : G.blue 1 11) (b2_8 : G.blue 2 8) : Has 12 9 G.red ∨ Has 12 9 G.blue := by
  rcases e13 G with r1_5|b1_5
  · rcases e30 G with r3_6|b3_6
    · rcases e40 G with r4_10|b4_10
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (cyc9 0 1 5 4 10 11 6 3 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · rcases e43 G with r5_7|b5_7
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (cyc9 0 9 2 3 6 7 5 4 10 rfl r0_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
            · exact Or.inr (cyc9 0 1 11 6 7 3 2 8 10 rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
          · exact Or.inr (cyc9 2 3 7 5 4 6 11 10 8 rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (cyc9 0 1 5 9 8 7 6 3 2 rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · rcases e3 G with r0_5|b0_5
          · rcases e1 G with r0_3|b0_3
            · rcases e59 G with r9_11|b9_11
              · rcases e46 G with r5_10|b5_10
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (cyc9 0 1 5 10 11 9 2 3 6 rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                  · exact Or.inr (cyc9 0 1 11 10 8 2 3 7 6 rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e38 G with r4_8|b4_8
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (cyc9 0 1 5 4 8 9 7 6 3 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (cyc9 0 1 5 4 8 9 11 10 3 rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · exact Or.inr (cyc9 2 3 10 5 4 6 7 9 8 rfl (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (cyc9 1 7 3 2 8 4 5 10 11 rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (cyc9 2 3 7 6 4 10 11 9 8 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (cyc9 0 1 7 6 4 10 8 2 3 rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (cyc9 0 1 7 3 2 8 10 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
    · rcases e2 G with r0_4|b0_4
      · rcases e57 G with r8_11|b8_11
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (cyc9 0 1 5 9 8 11 10 3 2 rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (cyc9 0 2 9 8 11 10 1 5 4 rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (cyc9 0 1 5 4 10 11 8 9 2 rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e3 G with r0_5|b0_5
                · rcases e44 G with r5_8|b5_8
                  · rcases e17 G with r1_9|b1_9
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (cyc9 0 1 9 2 10 11 8 5 4 rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e8 G with r0_10|b0_10
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (cyc9 0 1 5 3 2 9 8 11 10 rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (cyc9 1 7 6 4 5 3 2 8 10 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_1 G b1_10))
                          · exact Or.inr (cyc9 0 1 11 4 6 7 3 2 10 rfl (b0_1 G) b1_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · exact Or.inr (cyc9 1 7 5 4 6 3 2 10 11 rfl b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (cyc9 1 7 6 4 10 3 2 8 9 rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (cyc9 1 7 3 2 8 5 4 10 11 rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (cyc9 0 1 7 3 2 8 10 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · rcases e3 G with r0_5|b0_5
          · rcases e46 G with r5_10|b5_10
            · rcases e14 G with r1_6|b1_6
              · rcases e28 G with r3_4|b3_4
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (cyc9 0 1 6 7 5 4 3 2 9 rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · exact Or.inr (cyc9 2 3 6 7 5 4 11 10 8 rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                · exact Or.inr (cyc9 1 7 6 4 3 2 8 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
              · rcases e39 G with r4_9|b4_9
                · rcases e27 G with r2_11|b2_11
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (cyc9 0 1 5 10 11 2 3 4 9 rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                    · exact Or.inr (cyc9 1 7 6 4 3 2 8 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e17 G with r1_9|b1_9
                      · rcases e44 G with r5_8|b5_8
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (cyc9 0 1 5 4 9 2 3 11 10 rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (cyc9 0 1 5 4 9 7 6 11 10 rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (cyc9 0 1 5 4 3 2 9 7 6 rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (cyc9 0 1 7 3 2 8 10 11 6 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                · exact Or.inr (cyc9 1 7 6 4 3 2 8 10 11 rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (cyc9 1 6 3 2 11 10 8 9 7 rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_1 G b1_7))
                        · exact Or.inr (cyc9 1 6 7 3 2 8 5 4 11 rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_1 G b1_11))
                      · exact Or.inr (cyc9 1 6 7 3 2 11 10 8 9 rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (cyc9 0 1 6 7 3 2 8 11 10 rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (cyc9 1 6 7 3 2 8 9 4 11 rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_1 G b1_11))
            · exact Or.inr (cyc9 2 3 7 6 4 5 10 11 8 rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
          · exact Or.inr (cyc9 0 1 7 3 2 8 11 4 5 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (cyc9 0 1 7 3 2 8 10 11 4 rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
  · exact Or.inr (cyc9 1 5 4 11 10 8 2 3 7 rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_1 G b1_7))
end WildCycles.Diagonal
