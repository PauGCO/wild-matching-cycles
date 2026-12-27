import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_436 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (b4_11 : G.blue 4 11) (r5_6 : G.red 5 6) (r1_6 : G.red 1 6) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e29 G with r3_5|b3_5
    · rcases e49 G with r6_9|b6_9
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 167157530108160 2 3 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e24 G with r2_8|b2_8
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 442437507105 0 1 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
              · rcases e46 G with r5_10|b5_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 57215529918720 2 3 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 167155870160400 1 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 9930020251425 0 1 6 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 132392454201600 2 3 5 4 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e22 G with r2_6|b2_6
                              · rcases e43 G with r5_7|b5_7
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 40893821985 0 1 3 2 6 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 40925283105 0 1 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 40924042785 0 1 4 5 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 590346212385 0 1 6 2 3 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 75905013676065 0 1 6 11 10 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 132217716316705 0 1 4 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 141173163534625 0 1 4 5 8 9 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 132354522061345 0 1 7 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 383382485025 0 1 6 7 9 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 27188758305 0 1 4 6 7 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
                                    · exact Or.inr (fast10 148434953266465 0 1 7 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 186093786072865 0 1 4 9 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e30 G with r3_6|b3_6
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 27708179745 0 1 6 3 2 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 130038862782720 2 3 5 9 8 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4))
                                      · rcases e25 G with r2_9|b2_9
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 75894089130240 2 3 5 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e5 G with r0_7|b0_7
                                              · exact Or.inl (fast9 509280797985 0 1 6 3 2 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 581490984225 0 1 6 3 2 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                  · rcases e33 G with r3_9|b3_9
                                                    · exact Or.inl (fast9 589790672400 1 6 4 5 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                                                    · exact Or.inr (fast10 88511569557025 0 1 7 6 11 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 130404602893345 0 1 7 2 3 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 134428188055585 0 1 8 9 4 5 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 95177348380705 0 1 7 6 11 10 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 132354522061345 0 1 7 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 123807600236065 0 1 7 6 3 2 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 76528533137185 0 1 7 11 10 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 141172152969505 0 1 7 6 8 9 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                · rcases e25 G with r2_9|b2_9
                  · rcases e16 G with r1_8|b1_8
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 36831520545 0 1 6 4 5 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 22607918625 0 1 6 7 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 113902619992320 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 96757905782305 0 1 7 6 11 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 10330277650465 0 1 7 6 8 9 4 5 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_0 G b0_3))
                    · exact Or.inr (fast10 183906211301665 0 1 8 9 4 5 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 76416870230305 0 1 7 11 10 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · rcases e3 G with r0_5|b0_5
              · rcases e30 G with r3_6|b3_6
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57197817004065 0 1 11 10 8 7 6 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_0 G r0_5))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 95137880358945 0 1 6 3 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 7176950138145 0 1 6 3 2 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e46 G with r5_10|b5_10
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 581524538145 0 1 2 3 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 444588901665 0 1 6 3 2 9 8 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_0 G r0_5))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 129764979965985 0 1 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3669919567905 0 1 10 5 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 179727211447585 0 1 10 3 2 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 150993878033185 0 1 2 8 9 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                              · exact Or.inr (fast10 176365051942945 0 1 7 5 4 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 76455524895265 0 1 7 11 10 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 76519943333665 0 1 7 11 10 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                · exact Or.inr (fast10 176502554056225 0 1 7 6 3 2 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_0 G b0_11))
              · rcases e11 G with r1_3|b1_3
                · rcases e54 G with r7_10|b7_10
                  · rcases e22 G with r2_6|b2_6
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 167568221414160 1 3 2 6 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                      · exact Or.inr (fast10 57754436326945 0 1 11 10 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 148434953266465 0 1 7 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 4978683500065 0 1 7 10 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 92938808407585 0 1 3 10 11 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 132285865564705 0 1 7 6 9 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e6 G with r0_8|b0_8
      · rcases e58 G with r9_10|b9_10
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 148885097152545 0 1 6 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
          · exact Or.inr (fast10 70803350067745 0 1 7 11 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 76279433370145 0 1 7 11 10 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 76528540475425 0 1 7 11 10 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
  · exact Or.inr (fast10 132302978325025 0 1 7 8 9 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_437 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (b4_11 : G.blue 4 11) (r5_6 : G.red 5 6) (b1_6 : G.blue 1 6) (r7_8 : G.red 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e46 G with r5_10|b5_10
    · rcases e35 G with r3_11|b3_11
      · exact Or.inl (fast9 57829424636160 2 3 11 10 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
      · rcases e3 G with r0_5|b0_5
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 167294969053440 2 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 345335411745 0 1 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57197817495585 0 1 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 5031677272320 2 3 8 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 4627417792545 0 1 9 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 95074520177185 0 1 6 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e22 G with r2_6|b2_6
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 10411074462465 0 3 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 10411074454305 0 1 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 10412697334785 0 5 3 2 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 10403822372865 0 5 4 6 7 8 9 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 150856438077985 0 1 9 8 3 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (fast10 129968008878625 0 1 9 8 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169687832867425 0 2 3 8 9 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e32 G with r3_8|b3_8
              · rcases e39 G with r4_9|b4_9
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 23212868385 0 1 2 3 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57745844758305 0 1 11 10 8 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 9178352858145 0 1 3 2 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 113882223878400 2 3 8 7 6 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_2 G r2_9))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 495079299105 0 1 8 7 6 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167550976541985 0 1 8 3 2 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 9085845307425 0 1 8 9 4 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 427752375585 0 1 8 3 2 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e13 G with r1_5|b1_5
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 40386446625 0 1 5 3 2 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_0 G r0_8))
                                                · rcases e31 G with r3_7|b3_7
                                                  · exact Or.inl (fast9 589856981025 0 1 5 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 148885044479265 0 1 5 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                    · rcases e48 G with r6_8|b6_8
                                                      · rcases e24 G with r2_8|b2_8
                                                        · rcases e43 G with r5_7|b5_7
                                                          · rcases e30 G with r3_6|b3_6
                                                            · exact Or.inl (fast9 588497839905 0 1 5 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e21 G with r2_5|b2_5
                                                              · rcases e59 G with r9_11|b9_11
                                                                · exact Or.inl (fast9 132392370062625 0 1 5 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                · rcases e4 G with r0_6|b0_6
                                                                  · exact Or.inl (fast9 506960827425 0 1 5 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                                                                  · rcases e28 G with r3_4|b3_4
                                                                    · exact Or.inl (fast9 40923190305 0 1 5 2 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                                                    · exact Or.inr (fast10 113802037510945 0 1 2 3 4 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                              · exact Or.inr (fast10 113252537565985 0 1 2 5 4 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 131942525082145 0 1 6 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 150995598353185 0 1 2 8 9 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 186398728536865 0 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 96759006403105 0 1 5 4 11 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 111051807365665 0 1 6 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 132311886633505 0 1 6 7 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 141107980118305 0 1 6 7 9 8 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 132230601021985 0 1 8 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 93022666633825 0 2 3 10 11 1 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 158700173527585 0 1 6 7 9 8 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 132286117222945 0 1 6 7 9 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_4 G b4_9) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 167496258714145 0 1 6 7 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
        · rcases e32 G with r3_8|b3_8
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 5031677272320 2 3 8 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
            · rcases e20 G with r2_4|b2_4
              · rcases e57 G with r8_11|b8_11
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 94781480444160 2 3 9 8 11 10 5 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_4 G r4_6) (r4_2 G r2_4))
                  · exact Or.inr (fast10 148778802307105 0 1 6 7 9 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 132311886633505 0 1 6 7 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 94559135168545 0 1 6 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e39 G with r4_9|b4_9
            · rcases e17 G with r1_9|b1_9
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 167294970036480 2 9 4 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e54 G with r7_10|b7_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167333911068705 0 1 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e49 G with r6_9|b6_9
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167265191592720 1 9 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 7251839688960 2 3 6 4 5 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 149079727407360 2 4 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                              · exact Or.inr (fast10 141245178007585 0 1 7 6 3 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 141033902532385 0 1 6 9 8 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 94559135168545 0 1 6 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 146236181669665 0 1 6 7 10 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 7238151840000 2 3 6 7 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                · exact Or.inr (fast10 140962817462305 0 1 9 8 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 88541885980705 0 1 6 7 11 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 96758155090465 0 1 6 7 11 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · rcases e2 G with r0_4|b0_4
    · rcases e13 G with r1_5|b1_5
      · rcases e32 G with r3_8|b3_8
        · rcases e46 G with r5_10|b5_10
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57197816512545 0 1 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e6 G with r0_8|b0_8
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 167139817693440 2 3 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 23211885345 0 1 2 3 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 4833855209505 0 1 5 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 92386763538465 0 1 5 10 11 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · exact Or.inr (fast10 132311886633505 0 1 6 7 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95220549056545 0 1 6 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 96758155090465 0 1 6 7 11 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 95211959122465 0 1 6 7 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
      · rcases e32 G with r3_8|b3_8
        · rcases e53 G with r7_9|b7_9
          · rcases e50 G with r6_10|b6_10
            · rcases e6 G with r0_8|b0_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57763106783265 0 1 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 23211885345 0 1 2 3 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 111089399531265 0 4 5 6 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 362797412385 0 1 3 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3888898179105 0 1 10 6 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167569561616385 0 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 129782187720705 0 4 5 7 6 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 148749048479745 0 4 5 9 7 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 10193973960705 0 4 5 9 8 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 130396331203105 0 1 6 7 3 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 99462856087585 0 1 5 4 11 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 93011819510305 0 1 3 10 11 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (fast10 93013539830305 0 1 3 10 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (fast10 131942525082145 0 1 6 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95219428390945 0 1 5 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 96758754744865 0 1 5 4 11 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 76418644141840 1 5 4 11 10 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 95210838456865 0 1 5 4 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
    · rcases e44 G with r5_8|b5_8
      · rcases e13 G with r1_5|b1_5
        · rcases e53 G with r7_9|b7_9
          · rcases e6 G with r0_8|b0_8
            · rcases e21 G with r2_5|b2_5
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 57197817504000 2 3 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                · rcases e39 G with r4_9|b4_9
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 40925279265 0 1 3 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57215529910305 0 1 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167157530099745 0 1 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 167569560633600 2 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 132256373932065 0 1 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 132393779331105 0 1 5 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 590394753825 0 1 2 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 517094019105 0 1 5 4 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 9180076572705 0 1 5 4 9 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e47 G with r5_11|b5_11
                                                · rcases e26 G with r2_10|b2_10
                                                  · exact Or.inl (fast9 150647680016640 2 3 8 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_2 G r2_10))
                                                  · rcases e29 G with r3_5|b3_5
                                                    · rcases e57 G with r8_11|b8_11
                                                      · rcases e18 G with r1_10|b1_10
                                                        · exact Or.inl (fast9 3888929636385 0 1 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                        · rcases e8 G with r0_10|b0_10
                                                          · exact Or.inl (fast9 150664855683105 0 1 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                                          · rcases e24 G with r2_8|b2_8
                                                            · rcases e54 G with r7_10|b7_10
                                                              · exact Or.inl (fast9 148474422362145 0 1 5 4 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                              · rcases e16 G with r1_8|b1_8
                                                                · rcases e3 G with r0_5|b0_5
                                                                  · rcases e5 G with r0_7|b0_7
                                                                    · exact Or.inl (fast9 28323566625 0 1 5 2 3 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                                    · rcases e4 G with r0_6|b0_6
                                                                      · exact Or.inl (fast9 506960827425 0 1 5 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                                                                      · rcases e28 G with r3_4|b3_4
                                                                        · exact Or.inl (fast9 40923190305 0 1 5 2 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                                                        · exact Or.inr (fast10 111532835510305 0 1 6 7 10 11 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_0 G b0_4))
                                                                  · exact Or.inr (fast10 146237037298465 0 1 2 3 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                                · exact Or.inr (fast10 183908754810145 0 1 8 9 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 134576508777505 0 1 3 2 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 182008701544225 0 1 7 6 10 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 88374381283105 0 1 6 7 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 146237036315425 0 1 2 3 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 88550465496865 0 1 6 7 11 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 111052949439265 0 1 2 3 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 95211959122465 0 1 6 7 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (fast10 158701307180065 0 1 3 2 9 8 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 96758155090465 0 1 6 7 11 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 95177600038945 0 1 6 7 11 10 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_0 G b0_4))
              · exact Or.inr (fast10 94559134185505 0 1 6 7 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 95220549056545 0 1 6 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 167470489564705 0 1 6 7 9 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
        · exact Or.inr (fast10 92360714891905 0 2 3 10 11 7 6 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 88614897060385 0 1 6 7 11 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_438 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (_r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (b3_10 : G.blue 3 10) (b4_11 : G.blue 4 11) (r5_6 : G.red 5 6) (b1_6 : G.blue 1 6) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e44 G with r5_8|b5_8
    · rcases e59 G with r9_11|b9_11
      · rcases e33 G with r3_9|b3_9
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 76100788035840 2 3 9 11 10 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_2 G r2_7))
          · rcases e3 G with r0_5|b0_5
            · rcases e38 G with r4_8|b4_8
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 369511318305 0 1 2 3 9 8 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_5 G r5_6) (r5_0 G r0_5))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 149078907555840 3 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 5722634461440 2 3 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 414870623265 0 1 5 2 3 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 111274140115200 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e17 G with r1_9|b1_9
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 111686332745505 0 1 5 8 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 130313606172705 0 1 5 4 8 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e49 G with r6_9|b6_9
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 167568152220705 0 1 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 53075185631265 0 1 11 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                              · rcases e48 G with r6_8|b6_8
                                                · exact Or.inl (fast9 149078402138145 0 1 5 4 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                · rcases e58 G with r9_10|b9_10
                                                  · rcases e25 G with r2_9|b2_9
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 9444638733345 0 1 3 2 5 4 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                      · rcases e53 G with r7_9|b7_9
                                                        · rcases e30 G with r3_6|b3_6
                                                          · exact Or.inl (fast9 652939318305 0 1 5 2 3 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                          · rcases e46 G with r5_10|b5_10
                                                            · rcases e18 G with r1_10|b1_10
                                                              · exact Or.inl (fast9 3952817405985 0 1 10 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                              · rcases e29 G with r3_5|b3_5
                                                                · rcases e47 G with r5_11|b5_11
                                                                  · rcases e4 G with r0_6|b0_6
                                                                    · exact Or.inl (fast9 442536317985 0 1 5 2 3 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                                                                    · rcases e22 G with r2_6|b2_6
                                                                      · exact Or.inl (fast9 652939314465 0 1 5 3 2 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                                      · rcases e8 G with r0_10|b0_10
                                                                        · exact Or.inl (fast9 10412698632225 0 1 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                        · rcases e26 G with r2_10|b2_10
                                                                          · exact Or.inl (fast9 7237023336225 0 1 5 4 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                                          · rcases e6 G with r0_8|b0_8
                                                                            · exact Or.inl (fast9 132392370066465 0 1 5 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                            · rcases e12 G with r1_4|b1_4
                                                                              · exact Or.inl (fast9 113902605238305 0 1 4 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                                              · exact Or.inr (fast10 75911802353185 0 1 4 11 10 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · exact Or.inl (fast9 414333883425 0 1 5 2 3 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                                    · exact Or.inr (fast10 148435774358305 0 1 2 3 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 111051807365665 0 1 6 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 183620145333025 0 1 2 3 6 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 111706311246625 0 1 2 3 10 11 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 186115797582625 0 1 2 9 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 186398728536865 0 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 111641886737185 0 1 2 3 10 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 131942525082145 0 1 6 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 132166176512545 0 1 9 8 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111778788819745 0 1 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 76098390392865 0 1 9 11 10 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 76594301593360 1 5 4 11 10 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 94560587118625 0 1 5 4 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 129743506135585 0 1 6 7 3 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 131963994675745 0 1 6 7 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 148435204924705 0 1 6 7 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · rcases e13 G with r1_5|b1_5
          · rcases e2 G with r0_4|b0_4
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 7178303373345 0 1 5 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 95137891418145 0 1 5 6 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                · exact Or.inr (fast10 76447783885345 0 1 6 11 10 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 167560683876385 0 1 6 7 8 9 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
          · exact Or.inr (fast10 88542364867105 0 1 5 4 11 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 132376311142945 0 1 6 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 131959386184225 0 1 7 8 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 132302978325025 0 1 7 8 9 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_439 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_5 : G.red 1 5) (b0_8 : G.blue 0 8) (b1_9 : G.blue 1 9) (r3_10 : G.red 3 10) (b1_2 : G.blue 1 2) (r3_6 : G.red 3 6) (b0_9 : G.blue 0 9) (b0_7 : G.blue 0 7) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · exact Or.inl (fast9 131981746847760 1 5 4 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
  · rcases e8 G with r0_10|b0_10
    · exact Or.inl (fast9 150635076145185 0 1 5 4 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e29 G with r3_5|b3_5
      · rcases e41 G with r4_11|b4_11
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 80781190041600 3 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10))
          · rcases e20 G with r2_4|b2_4
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 148804561608960 2 3 6 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                · rcases e50 G with r6_10|b6_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 158331942880545 0 1 5 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 146460365103360 2 3 9 8 10 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 131981747953920 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 150635075154960 1 5 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 148461000925440 2 3 5 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                              · exact Or.inr (fast10 186178829576065 0 7 6 8 9 3 2 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e27 G with r2_11|b2_11
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 123147604346145 0 1 5 3 2 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 164950487343360 2 3 5 4 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                                · exact Or.inr (fast10 388535763745 0 1 2 3 9 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_0 G b0_8))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 131943093583905 0 1 5 3 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                              · exact Or.inr (fast10 169738268473345 0 4 5 7 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11340702368545 0 1 2 3 9 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_0 G b0_10))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158331942880545 0 1 5 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 131943093276705 0 1 5 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                        · exact Or.inr (fast10 186253270065985 0 3 2 1 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 95221689893665 0 1 2 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e27 G with r2_11|b2_11
              · rcases e54 G with r7_10|b7_10
                · rcases e32 G with r3_8|b3_8
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 113251999302945 0 1 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 167569558544640 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 162742876381440 2 3 8 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 165507974242560 2 3 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                          · exact Or.inr (fast10 130294968746785 0 1 2 4 5 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 565483816225 0 1 8 3 2 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 161647659720960 2 3 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                  · exact Or.inr (fast10 11504478061345 0 1 2 4 5 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e44 G with r5_8|b5_8
                · rcases e43 G with r5_7|b5_7
                  · rcases e50 G with r6_10|b6_10
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 8350863663360 2 3 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 57829141647360 3 4 11 10 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_3 G r3_9))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 75906945327360 2 3 4 11 10 6 7 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_2 G r2_8))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 131943093276705 0 1 5 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 164929012518945 0 1 5 4 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 75894624579600 1 5 4 11 10 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 565483816225 0 1 8 3 2 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 169669267228705 0 1 7 6 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 132150393636385 0 1 9 5 4 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 169532365146145 0 1 9 6 7 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169621737375745 0 7 6 9 8 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e23 G with r2_7|b2_7
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 148462342775040 2 3 5 4 6 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
            · rcases e26 G with r2_10|b2_10
              · rcases e35 G with r3_11|b3_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 150635041478160 1 5 4 6 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                  · exact Or.inr (fast10 74185517105185 0 1 10 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 70886982234625 0 2 3 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 74185517105665 0 2 10 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
          · rcases e49 G with r6_9|b6_9
            · rcases e26 G with r2_10|b2_10
              · rcases e32 G with r3_8|b3_8
                · rcases e42 G with r5_6|b5_6
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167568236101665 0 1 5 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 131943093276705 0 1 5 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · exact Or.inr (fast10 169758590247745 0 3 2 1 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 133076964614400 2 3 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                    · exact Or.inr (fast10 141464502207265 0 1 2 7 6 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 169758590255905 0 1 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 132231848134945 0 1 8 9 5 4 11 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 169738273030945 0 1 2 7 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e49 G with r6_9|b6_9
        · rcases e41 G with r4_11|b4_11
          · rcases e37 G with r4_7|b4_7
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 167569306886400 2 3 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e39 G with r4_9|b4_9
                · rcases e48 G with r6_8|b6_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 111069793624320 2 3 6 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167155936284705 0 1 5 4 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 148805920170240 2 3 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 131943093276705 0 1 5 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 95139047604240 1 5 4 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 95138945245440 2 3 6 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                  · exact Or.inr (fast10 445222495105 0 3 2 4 5 9 8 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 185818597057825 0 1 6 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186107246413345 0 1 8 9 5 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 169686161455105 0 7 6 8 9 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169612560136225 0 1 8 9 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 7177044774945 0 1 5 4 3 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
              · exact Or.inr (fast10 726693865345 0 6 7 4 5 3 2 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 169539546932545 0 8 9 1 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e41 G with r4_11|b4_11
          · rcases e23 G with r2_7|b2_7
            · rcases e38 G with r4_8|b4_8
              · rcases e27 G with r2_11|b2_11
                · rcases e51 G with r6_11|b6_11
                  · rcases e37 G with r4_7|b4_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 123147000256545 0 1 5 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158331691095585 0 1 5 4 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 140739521828385 0 1 5 4 3 2 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 130041275162880 2 3 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 126463573827840 2 3 10 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                  · exact Or.inr (fast10 169758591230785 0 3 2 1 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 186105235793185 0 1 8 9 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 663443882785 0 1 2 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 164336190562560 2 3 4 5 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_2 G r2_11))
                      · exact Or.inr (fast10 169739126063905 0 1 2 3 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 130403936518945 0 1 2 3 5 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 148805903458560 2 3 6 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                  · exact Or.inr (fast10 169612560136225 0 1 8 9 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 582661587745 0 1 2 3 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · rcases e40 G with r4_10|b4_10
              · rcases e38 G with r4_8|b4_8
                · rcases e27 G with r2_11|b2_11
                  · rcases e46 G with r5_10|b5_10
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 164336190562560 2 3 4 5 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_2 G r2_11))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 92359114716705 0 1 5 10 11 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                        · exact Or.inr (fast10 289467434785 0 1 8 9 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 11284583057185 0 1 8 9 6 7 2 3 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_0 G b0_10))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e47 G with r5_11|b5_11
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 75868571000865 0 1 5 11 10 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · exact Or.inr (fast10 289467434785 0 1 8 9 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169532366812705 0 1 9 6 7 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 663443882785 0 1 2 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 582661587745 0 1 2 3 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 11202693002785 0 1 9 6 7 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 169539546932545 0 8 9 1 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_440 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_5 : G.red 1 5) (b0_8 : G.blue 0 8) (b1_9 : G.blue 1 9) (r3_10 : G.red 3 10) (b1_2 : G.blue 1 2) (r3_6 : G.red 3 6) (b0_9 : G.blue 0 9) (b0_7 : G.blue 0 7) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e14 G with r1_6|b1_6
    · rcases e48 G with r6_8|b6_8
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 130041025593360 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
        · rcases e46 G with r5_10|b5_10
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 123147000256545 0 1 5 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 165506620596480 2 3 6 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
              · rcases e43 G with r5_7|b5_7
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 74182828254480 1 5 10 11 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 127545649616400 1 5 4 10 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 161647659720960 2 3 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                      · exact Or.inr (fast10 113636254696225 0 1 2 3 9 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                · rcases e50 G with r6_10|b6_10
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 127545649616400 1 5 4 10 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 148449444307200 2 3 8 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · exact Or.inr (fast10 113613169242625 0 2 3 8 9 11 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 149096574092065 0 1 2 7 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132356547887905 0 1 2 3 4 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · rcases e59 G with r9_11|b9_11
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150633180325665 0 1 5 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e52 G with r7_8|b7_8
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 8827855736865 0 1 5 4 6 7 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 158909597963280 1 5 4 2 3 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 167127179032080 1 5 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 158911192891425 0 1 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 186032222332225 0 8 9 1 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 148436911735585 0 1 2 3 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 130403802559105 0 2 3 4 5 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e9 G with r0_11|b0_11
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 11503341667105 0 1 2 6 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 186032222332225 0 8 9 1 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 149095501349665 0 1 2 3 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 518238061345 0 1 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 662021039425 0 7 6 1 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e44 G with r5_8|b5_8
    · rcases e18 G with r1_10|b1_10
      · rcases e48 G with r6_8|b6_8
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 150635075032080 1 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e50 G with r6_10|b6_10
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 131943093276705 0 1 5 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
              · rcases e52 G with r7_8|b7_8
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 10411070150160 1 5 4 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167157530099745 0 1 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 151004408643600 1 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 150660797702400 2 3 6 4 5 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 186092935870465 0 7 6 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e8 G with r0_10|b0_10
                  · rcases e22 G with r2_6|b2_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 151139986440225 0 1 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 10411088021025 0 1 5 4 6 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 80265794848545 0 1 5 11 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 123736403821345 0 1 2 3 4 5 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                        · exact Or.inr (fast10 728121033505 0 1 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 508224447265 0 1 2 6 7 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                  · exact Or.inr (fast10 169613096024065 0 7 8 9 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 132150393636385 0 1 9 5 4 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 518238061345 0 1 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 74328712897825 0 1 10 11 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e50 G with r6_10|b6_10
      · rcases e8 G with r0_10|b0_10
        · rcases e49 G with r6_9|b6_9
          · rcases e22 G with r2_6|b2_6
            · rcases e18 G with r1_10|b1_10
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 9897050933025 0 1 5 4 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 133076964605985 0 1 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e54 G with r7_10|b7_10
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 150635075880225 0 1 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 88186961884705 0 1 9 8 11 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 150665848767265 0 1 2 3 4 5 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                    · exact Or.inr (fast10 140770395112225 0 1 2 3 4 5 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 74393137407265 0 1 10 11 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 226179315745 0 1 9 8 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 582662570785 0 1 2 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 169548134643745 0 1 9 8 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 92402523600385 0 7 6 10 11 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))

theorem b910_441 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_5 : G.red 1 5) (b0_8 : G.blue 0 8) (b1_9 : G.blue 1 9) (r3_10 : G.red 3 10) (b1_2 : G.blue 1 2) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · rcases e52 G with r7_8|b7_8
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 8827855736865 0 1 5 4 6 7 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
      · rcases e41 G with r4_11|b4_11
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 113903878275105 0 1 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e21 G with r2_5|b2_5
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 6629436183585 0 1 5 2 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 91278382997760 2 3 10 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                · rcases e54 G with r7_10|b7_10
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 129967062524160 2 3 9 8 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 111053227115280 1 5 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 150635076191265 0 1 5 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 662306248225 0 1 7 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 169841596052065 0 2 3 6 7 1 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 149161613738785 0 1 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · rcases e19 G with r1_11|b1_11
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 167569560633360 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e38 G with r4_8|b4_8
                  · rcases e8 G with r0_10|b0_10
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10329399789345 0 1 5 4 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 150656299302945 0 1 5 4 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e46 G with r5_10|b5_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 10412446973985 0 1 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 62708506755105 0 1 11 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 62673320838945 0 1 11 7 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 106216811660065 0 1 2 4 5 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 113911214916385 0 1 2 3 6 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 113936986293025 0 1 2 3 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 167126927373840 1 5 4 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 129766148800545 0 1 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 167486546998800 1 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 7733360485665 0 1 5 4 2 3 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 126462468890880 2 3 10 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 129783176582160 1 5 4 2 3 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_1 G r1_8))
                                      · exact Or.inr (fast10 169612692977185 0 1 8 9 5 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 74039198941200 1 5 10 11 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_1 G r1_7))
                                      · exact Or.inr (fast10 11202442323745 0 1 9 7 6 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 662306248225 0 1 7 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 75894625861665 0 1 5 11 10 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 169875141444865 0 7 6 3 2 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11477856109345 0 1 2 3 6 7 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169807529919265 0 1 2 3 6 7 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 525689504545 0 1 2 3 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
              · rcases e53 G with r7_9|b7_9
                · rcases e40 G with r4_10|b4_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167157530099745 0 1 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e50 G with r6_10|b6_10
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 7179393564705 0 1 5 4 6 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e58 G with r9_10|b9_10
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 9304395743265 0 1 5 4 7 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 10477123141665 0 1 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 74257669628160 2 3 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                    · exact Or.inr (fast10 169832184038785 0 7 6 3 2 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 57521043703585 0 1 11 10 9 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 53140177061665 0 1 11 8 9 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57836121909025 0 1 11 10 6 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 186025892668705 0 1 9 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 95219433808705 0 3 2 1 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e40 G with r4_10|b4_10
                  · rcases e8 G with r0_10|b0_10
                    · rcases e38 G with r4_8|b4_8
                      · rcases e50 G with r6_10|b6_10
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 10329399789345 0 1 5 4 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 150664855683105 0 1 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 150660275699745 0 1 5 6 7 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 53139071871265 0 1 11 8 9 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 57836121909025 0 1 11 10 6 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 525689504545 0 1 2 3 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 169540696696705 0 8 9 7 6 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 57657946120225 0 1 11 10 4 5 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
        · rcases e18 G with r1_10|b1_10
          · rcases e51 G with r6_11|b6_11
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 106207917637665 0 1 5 4 6 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e54 G with r7_10|b7_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 151141310726160 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10330472417040 1 5 4 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_1 G r1_10))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 113286560612385 0 1 5 4 6 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 151004341355280 1 5 2 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 115450132530960 1 5 4 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_1 G r1_10))
                                · exact Or.inr (fast10 105762114602785 0 1 9 5 4 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 130429660709665 0 1 2 3 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 70577744611105 0 1 9 11 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 159018571547425 0 1 2 3 6 7 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_0 G b0_9))
                · exact Or.inr (fast10 113458159132705 0 1 9 5 4 11 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
            · exact Or.inr (fast10 106214633980705 0 1 2 3 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 111712108225345 0 3 2 1 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e20 G with r2_4|b2_4
      · rcases e9 G with r0_11|b0_11
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 166028406711585 0 1 5 4 2 3 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
          · rcases e47 G with r5_11|b5_11
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 109214442266880 2 3 10 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
              · exact Or.inr (fast10 149097189229345 0 1 2 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 94766175918625 0 1 9 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e47 G with r5_11|b5_11
          · rcases e50 G with r6_10|b6_10
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 8349419857185 0 1 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e18 G with r1_10|b1_10
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 131943093276705 0 1 5 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 7699134965025 0 1 5 4 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 129766148800545 0 1 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 115450132530960 1 5 4 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_1 G r1_10))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e2 G with r0_4|b0_4
                              · rcases e58 G with r9_10|b9_10
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 70885586829345 0 1 5 11 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 6598231160865 0 1 5 7 6 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 4400315192865 0 1 5 10 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 4913446344225 0 1 5 10 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                              · rcases e12 G with r1_4|b1_4
                                                · rcases e23 G with r2_7|b2_7
                                                  · exact Or.inl (fast9 4400063534625 0 1 5 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                  · rcases e24 G with r2_8|b2_8
                                                    · exact Or.inl (fast9 4767417468705 0 1 5 10 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                    · rcases e8 G with r0_10|b0_10
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 97892627054625 0 1 4 5 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                                                        · rcases e53 G with r7_9|b7_9
                                                          · exact Or.inl (fast9 98373545951265 0 1 4 5 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                          · rcases e14 G with r1_6|b1_6
                                                            · exact Or.inl (fast9 97857659373345 0 1 6 7 11 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                            · rcases e54 G with r7_10|b7_10
                                                              · rcases e39 G with r4_9|b4_9
                                                                · rcases e26 G with r2_10|b2_10
                                                                  · rcases e33 G with r3_9|b3_9
                                                                    · exact Or.inl (fast9 10411004159265 0 1 5 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                    · rcases e32 G with r3_8|b3_8
                                                                      · exact Or.inl (fast9 10475428668705 0 1 5 4 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 176365371427105 0 1 6 7 5 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 186260976044065 0 1 6 7 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 663127343905 0 1 2 3 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                              · exact Or.inr (fast10 186326502621985 0 1 2 3 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 169532396173345 0 1 9 5 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                · exact Or.inr (fast10 662872225825 0 1 4 5 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 176430084850465 0 1 2 6 7 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 76529746838305 0 1 2 11 10 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 663444865825 0 1 2 3 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 186398980195105 0 1 2 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 581525193505 0 1 2 3 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 76457404924705 0 1 2 11 10 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                    · exact Or.inr (fast10 718964015905 0 1 2 3 6 7 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 186325680534145 0 2 3 6 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e21 G with r2_5|b2_5
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 94559133661200 1 4 6 7 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_1 G r1_5))
                · exact Or.inr (fast10 371384883745 0 1 4 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 186188849742625 0 1 2 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 176503384982305 0 1 2 3 6 7 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 251662792225 0 1 9 5 4 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
  · exact Or.inr (fast10 663128326945 0 1 2 3 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_442 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_5 : G.red 1 5) (b0_8 : G.blue 0 8) (b1_9 : G.blue 1 9) (b3_10 : G.blue 3 10) (r1_11 : G.red 1 11) (r4_7 : G.red 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · exact Or.inl (fast9 113903878275105 0 1 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 167569308975120 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
    · rcases e23 G with r2_7|b2_7
      · rcases e51 G with r6_11|b6_11
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 105555082647585 0 1 5 4 6 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 111276546597120 2 3 9 8 10 11 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_7 (r7_2 G r2_7))
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 167156908254480 1 5 4 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e20 G with r2_4|b2_4
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 167569225090320 1 5 4 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 167127749448720 1 5 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 167156990223120 1 3 2 7 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 129766400458785 0 1 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 167127749571600 1 5 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 165507976331280 1 5 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_1 G r1_11))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e2 G with r0_4|b0_4
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 113285470421025 0 1 5 6 7 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 59954858360865 0 1 11 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 92774137802785 0 1 3 10 11 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 94588947137040 1 2 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 131981495174160 1 5 4 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 582659229025 0 4 5 3 2 1 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 132356552803105 0 1 2 3 5 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 130294967775265 0 1 3 5 4 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 92911575642145 0 1 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 113286560612385 0 1 5 4 6 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                            · exact Or.inr (fast10 233946061345 0 1 9 5 4 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e10 G with r1_2|b1_2
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 131980929073680 1 2 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                · exact Or.inr (fast10 428042651425 0 1 8 4 5 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 574073750305 0 1 2 3 8 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 129991489180705 0 1 9 2 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e42 G with r5_6|b5_6
                        · rcases e47 G with r5_11|b5_11
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 92374133440545 0 1 8 10 11 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 105554529318945 0 1 5 6 7 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                              · exact Or.inr (fast10 148723527096865 0 1 8 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 52777758319905 0 1 11 7 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 94766175918625 0 1 9 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 57610946945280 2 3 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7))
                            · exact Or.inr (fast10 148641926912545 0 1 9 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 9004236708385 0 1 9 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 167155935171600 1 5 4 2 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 4979320041985 0 2 3 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e41 G with r4_11|b4_11
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 167157277328400 1 5 4 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 4979320041985 0 2 3 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 167333906240545 0 1 9 2 3 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                          · exact Or.inr (fast10 148641932787745 0 1 9 3 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · rcases e9 G with r0_11|b0_11
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 167157530099745 0 1 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 158331909203745 0 1 5 4 6 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 251662792225 0 1 9 5 4 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e44 G with r5_8|b5_8
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 57198636367905 0 1 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 186092935874305 0 7 6 9 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186040809064225 0 1 9 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 250524178465 0 1 9 6 7 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_0 G b0_8))
        · rcases e28 G with r3_4|b3_4
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 167157445117200 1 5 4 3 2 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
            · exact Or.inr (fast10 132166176512545 0 1 9 8 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · rcases e44 G with r5_8|b5_8
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 57198636367905 0 1 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 148643068076065 0 1 9 5 4 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 167569560633360 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 167157243774480 1 5 4 6 7 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                · exact Or.inr (fast10 113499963427105 0 1 9 7 6 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
      · rcases e28 G with r3_4|b3_4
        · rcases e14 G with r1_6|b1_6
          · rcases e57 G with r8_11|b8_11
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 167568151364880 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 123173372904720 1 5 4 3 2 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 123516970287120 1 5 4 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 158846768381985 0 1 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 167568219635745 0 1 5 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 166060618962465 0 1 5 4 3 2 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 167155887071265 0 1 6 5 4 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 166061746225185 0 1 6 7 4 5 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 158331087255585 0 1 5 6 7 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 129991485724705 0 1 9 4 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 129951086152225 0 1 9 4 5 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 133076964605985 0 1 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 167569273454625 0 1 6 7 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 11203259963425 0 1 9 4 5 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 169532399813665 0 1 9 2 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 95684414472225 0 1 6 7 11 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 186094040811265 0 4 5 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 130041025593360 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e4 G with r0_6|b0_6
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 92373632090145 0 1 8 10 11 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 186242675725345 0 1 8 2 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 6805817423905 0 1 9 4 5 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 186025359983905 0 1 9 3 2 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 167376284841505 0 1 9 6 7 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
          · rcases e9 G with r0_11|b0_11
            · rcases e57 G with r8_11|b8_11
              · rcases e46 G with r5_10|b5_10
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 158845073905185 0 1 5 4 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 158846768381985 0 1 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 167568152481825 0 1 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 123147604219425 0 1 5 4 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 158330835597345 0 1 5 7 6 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 163853005781025 0 1 5 4 10 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 158910941233185 0 1 5 4 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 158331120678945 0 1 5 4 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                                              · rcases e39 G with r4_9|b4_9
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 128668634683425 0 1 4 5 10 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                  · rcases e5 G with r0_7|b0_7
                                                    · exact Or.inl (fast9 146744272945185 0 1 4 5 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                    · rcases e20 G with r2_4|b2_4
                                                      · rcases e11 G with r1_3|b1_3
                                                        · exact Or.inl (fast9 166060622165025 0 1 3 2 4 5 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                                                        · rcases e38 G with r4_8|b4_8
                                                          · rcases e51 G with r6_11|b6_11
                                                            · rcases e31 G with r3_7|b3_7
                                                              · exact Or.inl (fast9 158331691099425 0 1 5 4 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                                              · rcases e15 G with r1_7|b1_7
                                                                · exact Or.inl (fast9 165507375562785 0 1 7 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                · rcases e52 G with r7_8|b7_8
                                                                  · exact Or.inl (fast9 163855019999265 0 1 4 5 10 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                                                                  · rcases e35 G with r3_11|b3_11
                                                                    · rcases e22 G with r2_6|b2_6
                                                                      · exact Or.inl (fast9 158331942753825 0 1 5 4 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                      · rcases e8 G with r0_10|b0_10
                                                                        · exact Or.inl (fast9 115964117210145 0 1 4 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                        · rcases e21 G with r2_5|b2_5
                                                                          · exact Or.inl (fast9 158331942884385 0 1 5 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                          · exact Or.inr (fast10 11430039427105 0 1 6 7 8 9 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
                                                                    · rcases e50 G with r6_10|b6_10
                                                                      · exact Or.inl (fast9 165507722575905 0 1 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                      · exact Or.inr (fast10 76529707005985 0 1 3 11 10 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 93022381422625 0 1 3 10 11 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 654351741985 0 1 3 2 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 663630529825 0 1 6 3 2 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 663093789985 0 1 6 3 2 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 654349399585 0 1 4 5 7 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 580954776865 0 1 6 7 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 149122398053665 0 1 6 7 2 3 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 149096618812705 0 1 6 7 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 8384910222625 0 1 6 7 2 3 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 113912246732065 0 1 6 7 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 132216329247265 0 1 6 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 8359138845985 0 1 6 7 2 3 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 149161043322145 0 1 6 7 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 186033907992385 0 8 9 1 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e48 G with r6_8|b6_8
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e10 G with r1_2|b1_2
              · rcases e44 G with r5_8|b5_8
                · rcases e54 G with r7_10|b7_10
                  · rcases e40 G with r4_10|b4_10
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 158628181389840 1 2 3 9 8 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 r7_11 (r11_1 G r1_11))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 158555283259920 1 2 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 158349124842000 1 2 3 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 131960273436705 0 1 5 8 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                              · exact Or.inr (fast10 186094040811265 0 4 5 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 662557910305 0 1 6 7 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 186025033365025 0 1 9 6 7 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186025775556385 0 1 9 5 4 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 250527381025 0 1 9 6 7 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 148462342766625 0 1 5 4 6 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e51 G with r6_11|b6_11
                  · rcases e44 G with r5_8|b5_8
                    · rcases e40 G with r4_10|b4_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 131960273436705 0 1 5 8 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · exact Or.inr (fast10 186094040811265 0 4 5 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 6050157052705 0 1 2 3 10 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 582662570785 0 1 2 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 176130321901345 0 1 9 5 4 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 251411130145 0 1 9 5 4 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_0 G b0_8))

theorem b910_443 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_5 : G.red 1 5) (b0_8 : G.blue 0 8) (b1_9 : G.blue 1 9) (b3_10 : G.blue 3 10) (r1_11 : G.red 1 11) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · rcases e50 G with r6_10|b6_10
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 167155901617680 1 5 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e47 G with r5_11|b5_11
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 78719606587425 0 1 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 113902588535040 2 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
            · rcases e4 G with r0_6|b0_6
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 76373263122465 0 1 5 11 10 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                · rcases e51 G with r6_11|b6_11
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 76373262630945 0 1 5 11 10 8 9 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_0 G r0_6))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e46 G with r5_10|b5_10
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 76375410081825 0 1 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 92359131301665 0 1 5 10 11 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 97199559278625 0 1 5 4 11 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                              · rcases e15 G with r1_7|b1_7
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 75893036285985 0 1 7 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · exact Or.inr (fast10 76115420407585 0 1 9 11 10 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 149096300307745 0 1 7 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 95137974976545 0 1 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · exact Or.inr (fast10 9003668511265 0 1 9 6 7 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 113498810321185 0 1 9 5 4 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 132148996905505 0 1 9 4 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e41 G with r4_11|b4_11
                · rcases e8 G with r0_10|b0_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 133076964605985 0 1 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 62672301553185 0 1 11 5 4 2 3 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 167374880077345 0 1 9 5 4 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                  · exact Or.inr (fast10 11438342313985 0 6 7 4 5 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 129951114744865 0 1 9 2 3 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 167569560633360 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
          · exact Or.inr (fast10 132148634163745 0 1 9 7 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 9003984067105 0 1 9 5 4 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · rcases e24 G with r2_8|b2_8
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 92373599650320 1 2 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
      · exact Or.inr (fast10 663128326945 0 1 2 3 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 250840713505 0 1 9 5 4 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))

theorem b910_444 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_5 : G.red 1 5) (b0_8 : G.blue 0 8) (b1_9 : G.blue 1 9) (b3_10 : G.blue 3 10) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e22 G with r2_6|b2_6
    · rcases e43 G with r5_7|b5_7
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 111275900739840 2 3 9 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
        · rcases e40 G with r4_10|b4_10
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 8350577590305 0 1 5 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 95139048587520 2 4 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
              · rcases e15 G with r1_7|b1_7
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 148462257787920 1 5 4 2 3 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 148805855151120 1 5 4 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e38 G with r4_8|b4_8
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 140739991598625 0 1 5 4 6 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 148436589741345 0 1 5 4 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e31 G with r3_7|b3_7
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158331909207585 0 1 5 4 6 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 6894387667200 2 3 7 9 8 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_2 G r2_6))
                                      · exact Or.inr (fast10 57690090936865 0 1 11 10 6 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 57700285192225 0 1 11 10 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 9003984067105 0 1 9 5 4 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57837724137505 0 1 11 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 57698599654945 0 1 11 10 3 2 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 113285554970880 2 3 4 5 7 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6))
                          · exact Or.inr (fast10 57727203561505 0 1 11 10 3 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57692836091425 0 1 11 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 93022414975585 0 2 3 10 11 1 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 92373631115520 2 3 8 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6))
            · exact Or.inr (fast10 57690007378465 0 1 11 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e49 G with r6_9|b6_9
        · rcases e30 G with r3_6|b3_6
          · rcases e23 G with r2_7|b2_7
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150635076125985 0 1 5 4 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 148805920170240 2 3 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                · rcases e24 G with r2_8|b2_8
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 129766147687440 1 5 4 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                    · exact Or.inr (fast10 663158534785 0 2 3 4 5 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 57763022920225 0 1 11 10 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 57837917066785 0 1 11 10 3 2 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 57838017728545 0 1 11 10 3 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e40 G with r4_10|b4_10
          · rcases e47 G with r5_11|b5_11
            · rcases e28 G with r3_4|b3_4
              · rcases e23 G with r2_7|b2_7
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 146460808454400 2 3 9 8 10 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 140739521828385 0 1 5 4 3 2 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 127558790488320 2 3 8 10 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                        · exact Or.inr (fast10 57684002885665 0 1 11 10 3 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 132149000837665 0 1 9 5 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57837917066785 0 1 11 10 3 2 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 131981746832400 1 5 4 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                · exact Or.inr (fast10 289465211425 0 1 8 9 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 132148969380385 0 1 9 6 7 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 9003667528225 0 1 9 6 7 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e5 G with r0_7|b0_7
      · rcases e53 G with r7_9|b7_9
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 95140239900705 0 1 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
          · rcases e44 G with r5_8|b5_8
            · rcases e4 G with r0_6|b0_6
              · rcases e54 G with r7_10|b7_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 582243136545 0 1 3 2 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 509108028705 0 1 5 4 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 92947395000865 0 1 3 10 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 113458159094305 0 1 9 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · exact Or.inr (fast10 113456028420385 0 1 9 5 4 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 132164739308065 0 1 9 8 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57838294554145 0 1 11 10 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 130404384265345 0 7 6 2 3 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
  · exact Or.inr (fast10 57836038477345 0 1 11 10 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_445 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (r1_2 : G.red 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · exact Or.inl (fast9 6618672022305 0 1 2 3 8 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 164950483944225 0 1 2 3 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 111069868143120 1 2 3 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
      · rcases e30 G with r3_6|b3_6
        · rcases e34 G with r3_10|b3_10
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 111052688278305 0 1 2 3 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e7 G with r0_9|b0_9
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 130363078755105 0 1 2 3 6 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 123799831855905 0 1 2 3 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 113903941976865 0 1 2 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 176512255067425 0 1 4 5 2 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
              · rcases e48 G with r6_8|b6_8
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 148462339375905 0 1 2 3 6 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 131981744554785 0 1 2 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 150995849982480 1 2 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e35 G with r3_11|b3_11
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150656547570465 0 1 2 3 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 113903912816640 3 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 130041023312400 1 2 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 76519982960640 3 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9))
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 115965528576000 3 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 149079187595520 2 3 7 6 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                              · exact Or.inr (fast10 662018816065 0 7 6 1 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 149096655618145 0 4 5 7 6 1 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 662591451745 0 2 3 7 6 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 185969522507905 0 9 8 4 5 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 76527736140385 0 2 3 11 10 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 186032220226945 0 8 9 3 2 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e57 G with r8_11|b8_11
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 148449444307200 2 3 8 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 148462311317760 2 3 6 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 150931425473040 1 2 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 186114411790465 0 7 6 9 8 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 148462311317760 2 3 6 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 111070404882960 1 2 3 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                                      · exact Or.inr (fast10 186161943308065 0 1 7 6 9 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 76527733802785 0 1 4 11 10 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 186259855332385 0 1 4 2 3 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 148449444307200 2 3 8 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                            · exact Or.inr (fast10 111633334730785 0 1 4 5 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 113839519764480 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8))
                            · exact Or.inr (fast10 186368953353505 0 1 4 5 2 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 663442642465 0 1 4 5 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e15 G with r1_7|b1_7
                  · rcases e23 G with r2_7|b2_7
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 4834388816400 1 2 3 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e35 G with r3_11|b3_11
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 113903941988880 1 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 131981744554785 0 1 2 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 4422078247440 1 2 3 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 75868827759120 1 2 3 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_1 G r1_7))
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 6960397627920 1 2 3 8 9 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_1 G r1_7))
                                        · exact Or.inr (fast10 186325432533025 0 1 5 7 6 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186398732910625 0 1 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186189101596705 0 1 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 727867155745 0 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e5 G with r0_7|b0_7
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 129766397068065 0 1 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 123871290418465 0 1 4 5 2 3 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 176283232671745 0 7 6 8 9 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186189101596705 0 1 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 113613025063440 1 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                      · exact Or.inr (fast10 176576427918625 0 1 4 5 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e46 G with r5_10|b5_10
                      · rcases e28 G with r3_4|b3_4
                        · rcases e58 G with r9_10|b9_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 7699138167585 0 1 2 3 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 162944739840000 3 8 9 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11))
                              · exact Or.inr (fast10 176356531935265 0 1 7 6 8 9 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186398731796545 0 4 5 1 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 434672146465 0 1 7 6 8 9 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 185969207083105 0 9 8 6 7 1 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 434674235425 0 1 7 6 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
          · rcases e38 G with r4_8|b4_8
            · rcases e57 G with r8_11|b8_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 123181357155105 0 1 2 3 6 7 11 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_0 G r0_4))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 113273722651425 0 1 2 3 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 123799831855905 0 1 2 3 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 123164787290640 1 2 3 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150663242072865 0 1 2 3 6 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 130041023312400 1 2 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 132303934206480 1 2 3 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 148462310334720 2 3 6 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                      · exact Or.inr (fast10 186300200353825 0 1 4 5 6 7 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176405199676705 0 1 4 5 2 3 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 518235841825 0 1 4 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 132303934206480 1 2 3 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
                            · exact Or.inr (fast10 186162677516065 0 1 4 5 9 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818058950465 0 7 6 1 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 132310766950945 0 1 4 5 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 186178248869665 0 1 4 8 9 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e53 G with r7_9|b7_9
          · rcases e58 G with r9_10|b9_10
            · rcases e57 G with r8_11|b8_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 435805569825 0 1 2 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 8132923245345 0 1 2 3 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 113538937463040 2 3 8 9 7 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 150652252926480 1 2 3 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · exact Or.inr (fast10 363619125025 0 1 4 8 9 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 185818060047745 0 7 6 3 2 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e15 G with r1_7|b1_7
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 148797363597840 1 2 3 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                  · exact Or.inr (fast10 176510392821025 0 1 4 5 2 3 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176511150741025 0 1 7 6 3 2 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
            · rcases e5 G with r0_7|b0_7
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 148458061185825 0 1 2 3 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · exact Or.inr (fast10 186397389509665 0 1 5 2 3 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 113538937463040 2 3 8 9 7 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4))
                · exact Or.inr (fast10 186367815861505 0 7 6 3 2 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e44 G with r5_8|b5_8
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 150647962149120 2 3 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
              · exact Or.inr (fast10 186093789018145 0 1 5 9 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 435809393185 0 1 4 5 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_446 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (r2_4 : G.red 2 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · exact Or.inl (fast9 113538937463040 2 3 8 9 7 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4))
  · rcases e30 G with r3_6|b3_6
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 127557937209600 2 3 8 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
      · rcases e34 G with r3_10|b3_10
        · rcases e3 G with r0_5|b0_5
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 52777725749025 0 1 11 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 6820535488545 0 1 9 8 3 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 4411025286945 0 1 8 10 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e31 G with r3_7|b3_7
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 8349519401985 0 5 4 2 3 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3299954157345 0 1 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e22 G with r2_6|b2_6
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 30947173665 0 1 7 6 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167127497790465 0 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 111276026568960 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 75893037277440 2 3 7 11 10 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6))
                                  · exact Or.inr (fast10 74219019868705 0 1 10 11 5 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 94589198802945 0 3 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 74081614473505 0 1 10 11 5 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 131943159256065 0 5 4 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · exact Or.inr (fast10 74249688973345 0 1 10 11 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150635075032065 0 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 169613904078625 0 1 8 9 7 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 94589197820160 2 3 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
            · rcases e4 G with r0_6|b0_6
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 129968008876065 0 1 9 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e40 G with r4_10|b4_10
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 97200529547520 2 3 6 7 11 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_2 G r2_4))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 8350255695105 0 6 7 3 2 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 4413230249505 0 1 8 10 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 131943157158945 0 1 4 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 92373598675200 2 3 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73668772783905 0 1 10 11 7 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 111276026568960 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                    · exact Or.inr (fast10 74219019868705 0 1 10 11 5 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 141220223621665 0 1 4 5 6 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 3878506751265 0 1 10 4 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 73668722522145 0 1 10 11 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · exact Or.inr (fast10 516849025825 0 1 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 74176237967905 0 1 10 11 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 123173370811425 0 1 4 2 3 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 111276026568960 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                        · exact Or.inr (fast10 92938803845665 0 1 4 10 11 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 111276026568960 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                      · exact Or.inr (fast10 132310773613345 0 1 2 3 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 111340451078400 2 3 8 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                · rcases e35 G with r3_11|b3_11
                  · rcases e52 G with r7_8|b7_8
                    · rcases e11 G with r1_3|b1_3
                      · rcases e41 G with r4_11|b4_11
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 654815081505 0 1 3 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 148461249441825 0 1 3 6 7 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 148658851488000 2 3 9 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 94590363509520 1 3 2 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 9931944440865 0 1 3 2 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169669520549665 0 1 6 7 9 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 113802041688865 0 1 2 5 4 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 113802042422305 0 1 3 2 5 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 95075983950625 0 1 2 5 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 88543340806945 0 1 2 3 11 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
        · rcases e14 G with r1_6|b1_6
          · rcases e6 G with r0_8|b0_8
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 131980100781345 0 1 6 3 2 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e5 G with r0_7|b0_7
                · rcases e16 G with r1_8|b1_8
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 4419581667105 0 1 6 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 8834805810465 0 1 6 3 2 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 131981716488225 0 1 6 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 225888917025 0 1 9 8 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 132148633180705 0 1 9 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 111671425123105 0 1 2 3 10 11 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_0 G b0_5))
                      · exact Or.inr (fast10 111703520396065 0 1 2 3 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 132229163817505 0 1 8 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111671842915105 0 1 2 3 10 11 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_0 G b0_7))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 95138945245440 2 3 6 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
              · exact Or.inr (fast10 111712107250465 0 1 2 3 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 132286123121185 0 1 6 7 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e8 G with r0_10|b0_10
      · rcases e57 G with r8_11|b8_11
        · rcases e38 G with r4_8|b4_8
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 150635073057825 0 1 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 10119077647905 0 1 9 8 3 2 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 r6_10 (r10_0 G r0_10))
              · rcases e9 G with r0_11|b0_11
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 9930837161505 0 1 7 6 4 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 158344824636705 0 1 8 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167155882812705 0 1 6 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 111340451078400 2 3 8 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 127557937209600 2 3 8 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                            · exact Or.inr (fast10 76280635628065 0 1 5 11 10 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 289215772705 0 1 8 9 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 78079662301440 2 3 8 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                  · exact Or.inr (fast10 186300204335905 0 1 2 3 6 7 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 435808410145 0 1 5 4 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 127557937209600 2 3 8 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
          · exact Or.inr (fast10 70804552325665 0 1 5 11 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 127557937209600 2 3 8 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
        · exact Or.inr (fast10 169807529919265 0 1 2 3 6 7 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_447 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (_b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (_b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (r3_10 : G.red 3 10) (r0_9 : G.red 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 113903942172705 0 1 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e3 G with r0_5|b0_5
    · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
    · rcases e30 G with r3_6|b3_6
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 61127132209185 0 1 11 7 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 76520043343905 0 1 7 11 10 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e33 G with r3_9|b3_9
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 95211959119905 0 1 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e52 G with r7_8|b7_8
                · rcases e35 G with r3_11|b3_11
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 109505895493665 0 1 10 6 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 95211959250945 0 4 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 111705426432000 3 6 4 5 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e53 G with r7_9|b7_9
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 106143461679360 2 3 6 4 5 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 131981747953920 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 76519976232705 0 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 111641014575360 2 3 6 4 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8))
                                      · exact Or.inr (fast10 129744960303745 0 2 3 5 4 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 73707385463040 2 3 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8))
                                · exact Or.inr (fast10 517100679745 0 2 3 1 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e9 G with r0_11|b0_11
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 167277249327105 0 9 8 7 6 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 57616992213025 0 1 11 10 5 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_0 G b0_4))
                                · exact Or.inr (fast10 186113821144705 0 4 5 9 8 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 95147290266145 0 1 7 6 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e40 G with r4_10|b4_10
                      · rcases e48 G with r6_8|b6_8
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 150772516204545 0 9 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 150783508496385 0 9 8 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 150793986520065 0 9 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 10047630884865 0 9 8 3 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 74321556959265 0 1 10 11 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 169695000954640 1 6 7 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 111051809585185 0 1 6 7 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 176283231688720 1 7 6 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_1 G b1_11))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 150785396593665 0 9 8 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 93011822470945 0 1 4 10 11 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 148659924967680 2 3 9 8 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · exact Or.inr (fast10 169685574453025 0 1 4 8 9 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169326487504705 0 5 4 1 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e27 G with r2_11|b2_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 164052836163840 2 3 9 8 10 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 78718999487745 0 6 7 11 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 57692591030305 0 1 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74321556959265 0 1 10 11 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 169686413543440 1 6 7 8 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 148868996008225 0 1 6 7 8 9 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_0 G b0_5))
            · rcases e48 G with r6_8|b6_8
              · rcases e8 G with r0_10|b0_10
                · rcases e52 G with r7_8|b7_8
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 115601058055425 0 9 8 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 111705438830625 0 1 6 3 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 150785401094145 0 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e46 G with r5_10|b5_10
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 10047631867905 0 9 8 3 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 589545436705 0 1 6 7 4 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 95211959250945 0 4 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 57681416718625 0 1 11 10 5 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_0 G b0_4))
                              · exact Or.inr (fast10 111670284289825 0 1 6 7 10 11 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_0 G b0_5))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 150785401094145 0 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 57763026007585 0 1 11 10 4 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 95211959119905 0 1 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 434926876705 0 1 6 7 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e57 G with r8_11|b8_11
                  · rcases e44 G with r5_8|b5_8
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 113903908434945 0 6 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 93011853062145 0 6 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 169737920730145 0 1 7 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e41 G with r4_11|b4_11
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 148462311317760 2 3 6 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 80845014896640 3 6 7 11 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_3 G r3_10))
                                · exact Or.inr (fast10 57520792471585 0 1 11 10 9 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 169325637424705 0 6 7 1 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 517986399265 0 1 3 2 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 169621150184065 0 2 3 9 8 5 4 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4) b1_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169840191169825 0 1 4 5 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 434675218465 0 1 7 6 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
      · rcases e52 G with r7_8|b7_8
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 60027620585505 0 1 11 7 6 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e54 G with r7_10|b7_10
            · rcases e5 G with r0_7|b0_7
              · rcases e57 G with r8_11|b8_11
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 8350009155585 0 7 6 4 5 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 7250497531905 0 7 6 4 5 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 130396096561185 0 1 7 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 57176623585825 0 1 11 10 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 165079332967425 0 9 8 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 186324866843920 1 7 6 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 185818346378785 0 1 7 6 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e49 G with r6_9|b6_9
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 8350326915105 0 1 7 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 53139354982945 0 1 11 8 9 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 53137447155745 0 1 11 8 9 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 176510865917200 1 7 6 3 2 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_1 G b1_11))
              · rcases e46 G with r5_10|b5_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 80480548884480 3 8 9 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10))
                  · exact Or.inr (fast10 53054277060385 0 1 11 9 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 57177445664545 0 1 11 10 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 57176058591265 0 1 11 10 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 654825444385 0 1 4 2 3 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))

theorem b910_448 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (r3_10 : G.red 3 10) (b0_9 : G.blue 0 9) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · exact Or.inl (fast9 225076334625 0 1 9 8 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
  · rcases e2 G with r0_4|b0_4
    · exact Or.inl (fast9 5722910318625 0 1 9 8 10 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
    · rcases e9 G with r0_11|b0_11
      · exact Or.inl (fast9 167350833795105 0 1 9 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 132166495260705 0 1 9 8 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
        · rcases e35 G with r3_11|b3_11
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 113903656914960 1 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · rcases e52 G with r7_8|b7_8
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 148658850926625 0 1 9 8 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                · rcases e44 G with r5_8|b5_8
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 53430558531840 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 10047912771600 1 9 8 5 4 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_1 G r1_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 148449475764480 2 3 8 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 151140491857920 3 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                              · exact Or.inr (fast10 74013466888225 0 1 10 11 9 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 74101078665505 0 1 10 11 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 75893036294400 2 3 7 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
                        · exact Or.inr (fast10 186163331794465 0 1 4 5 9 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e59 G with r9_11|b9_11
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 165507157463040 3 7 6 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 148724349477120 2 3 8 9 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167277819348240 1 9 8 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 57681416595745 0 1 11 10 5 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 10120956237345 0 1 9 8 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 169904617890625 0 3 2 1 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 132356301390625 0 1 2 4 5 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 165507157463040 3 7 6 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 115674072502305 0 1 9 8 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 169904617890625 0 3 2 1 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 132356301390625 0 1 2 4 5 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e49 G with r6_9|b6_9
                          · rcases e24 G with r2_8|b2_8
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 76519976232720 1 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 727015957345 0 3 2 7 6 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e11 G with r1_3|b1_3
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 113903942180880 1 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 186324279837985 0 1 4 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 726697202785 0 6 7 2 3 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 113976713151265 0 1 2 7 6 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 186261012742945 0 1 2 7 6 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186325437252385 0 1 2 7 6 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e30 G with r3_6|b3_6
                · rcases e29 G with r3_5|b3_5
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 113903944273920 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                    · exact Or.inr (fast10 517984183585 0 1 4 5 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 517986276385 0 1 4 2 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 581525193505 0 1 2 3 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · rcases e54 G with r7_10|b7_10
            · rcases e46 G with r5_10|b5_10
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 10047380209680 1 9 8 3 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_1 G r1_10))
                · rcases e38 G with r4_8|b4_8
                  · rcases e23 G with r2_7|b2_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 148449444307200 2 3 8 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · exact Or.inr (fast10 74255864714785 0 1 10 11 3 2 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · exact Or.inr (fast10 111053261404225 0 4 5 1 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 74320125056545 0 1 10 11 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
              · rcases e52 G with r7_8|b7_8
                · rcases e38 G with r4_8|b4_8
                  · rcases e23 G with r2_7|b2_7
                    · rcases e58 G with r9_10|b9_10
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 113265138213120 2 3 8 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 7114969063680 2 3 5 4 6 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 10047623300880 1 9 8 4 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_1 G r1_10))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 5787846385920 2 3 8 9 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
                              · exact Or.inr (fast10 73669871621665 0 1 10 11 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e48 G with r6_8|b6_8
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 225224005665 0 1 9 8 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 148449475764480 2 3 8 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                              · exact Or.inr (fast10 95073406173985 0 1 2 3 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 95146585637665 0 1 2 3 11 10 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                        · exact Or.inr (fast10 95041628422945 0 1 2 3 11 10 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e44 G with r5_8|b5_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 10047912771600 1 9 8 5 4 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_1 G r1_10))
                          · exact Or.inr (fast10 111053261404225 0 4 5 1 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 113976394404865 0 6 7 2 3 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 95146585637665 0 1 2 3 11 10 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                  · exact Or.inr (fast10 95283857343265 0 1 2 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 76384288387585 0 2 3 11 10 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 131943982458145 0 1 5 4 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_449 (_b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (r3_10 : G.red 3 10) (b0_9 : G.blue 0 9) (r3_7 : G.red 3 7) (_b1_9 : G.blue 1 9) (r5_8 : G.red 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 167156711235840 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11))
  · rcases e59 G with r9_11|b9_11
    · exact Or.inl (fast9 151140491857920 3 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
    · rcases e4 G with r0_6|b0_6
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 6620847501345 0 1 4 5 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e37 G with r4_7|b4_7
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 75893036294400 2 3 7 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
            · rcases e54 G with r7_10|b7_10
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 5051778474240 2 3 7 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e8 G with r0_10|b0_10
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 9931129761825 0 1 3 7 6 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 9910473818145 0 1 8 5 4 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_0 G r0_10))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 9926548488225 0 1 7 6 4 5 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 150655413469185 0 6 7 3 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 9922218850305 0 6 7 4 5 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 130430449222945 0 1 7 6 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 167813841356065 0 1 7 6 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 75893036285985 0 1 7 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 169875426641185 0 1 7 6 2 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 167814946293025 0 1 4 5 2 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 75893036294400 2 3 7 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
            · rcases e18 G with r1_10|b1_10
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 3338641293345 0 1 10 3 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                · exact Or.inr (fast10 141400359569185 0 1 5 4 7 6 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 74356463502625 0 1 10 11 2 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
      · rcases e54 G with r7_10|b7_10
        · rcases e53 G with r7_9|b7_9
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 151068801699840 3 6 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10))
            · rcases e18 G with r1_10|b1_10
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 3742267686945 0 1 10 3 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                · rcases e52 G with r7_8|b7_8
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 3322566623265 0 1 10 3 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 10192903676160 2 3 7 9 8 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_2 G r2_10))
                      · exact Or.inr (fast10 94835716425505 0 1 5 9 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 581525193505 0 1 2 3 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 74011051005985 0 1 10 11 9 5 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 150647962149120 2 3 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
            · exact Or.inr (fast10 130294714991905 0 1 5 4 2 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 132356301390625 0 1 2 4 5 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_450 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (r3_10 : G.red 3 10) (b0_9 : G.blue 0 9) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (b5_8 : G.blue 5 8) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 80781191024640 3 4 5 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10))
    · rcases e54 G with r7_10|b7_10
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 96311961657600 2 3 4 5 11 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 78437246177280 3 4 5 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7))
          · rcases e5 G with r0_7|b0_7
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 131956702789665 0 1 8 3 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 92374418530305 0 3 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e18 G with r1_10|b1_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 73704060383265 0 1 10 11 5 4 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                    · exact Or.inr (fast10 426367297825 0 1 8 7 6 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 74036654156065 0 1 10 11 9 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
            · rcases e11 G with r1_3|b1_3
              · rcases e26 G with r2_10|b2_10
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 146237035656225 0 1 3 2 10 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 80780555854080 2 3 7 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 115450739699745 0 1 3 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 97892627063040 2 3 4 5 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_2 G r2_10))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 78719606722560 3 4 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                            · exact Or.inr (fast10 380800221985 0 1 2 3 9 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 106071350858785 0 1 5 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 130294966650145 0 1 5 4 2 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 582662566945 0 1 3 2 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · rcases e27 G with r2_11|b2_11
        · rcases e19 G with r1_11|b1_11
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 62674180595745 0 1 11 5 4 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
            · exact Or.inr (fast10 11504478061345 0 1 2 4 5 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 57657092803105 0 1 11 10 7 6 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · exact Or.inr (fast10 113939194316065 0 1 5 4 2 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
  · rcases e49 G with r6_9|b6_9
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 95147604971520 3 4 5 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_3 G r3_8))
      · rcases e8 G with r0_10|b0_10
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 10412445876225 0 5 4 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 10412443779105 0 1 4 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e26 G with r2_10|b2_10
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 151004406554880 2 3 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e30 G with r3_6|b3_6
                  · rcases e35 G with r3_11|b3_11
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 150647957962785 0 1 8 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 150995849981985 0 1 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 150931375153185 0 1 6 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 728116712545 0 5 4 2 3 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_1 G b1_3) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 92949118586880 3 4 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8))
                      · exact Or.inr (fast10 95286004302625 0 1 2 3 11 10 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 727837791265 0 1 4 2 3 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 150995849981985 0 1 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e51 G with r6_11|b6_11
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 150931375153185 0 1 6 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 148805920170240 2 3 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · exact Or.inr (fast10 130469354013985 0 1 6 7 2 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 149161048540705 0 1 6 7 5 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 93086814307105 0 1 2 10 11 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e11 G with r1_3|b1_3
          · rcases e52 G with r7_8|b7_8
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 434992853025 0 1 3 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167157526966305 0 1 3 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e30 G with r3_6|b3_6
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 92949118586880 3 4 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 148805920170240 2 3 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e51 G with r6_11|b6_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 95139045322785 0 1 3 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e38 G with r4_8|b4_8
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 106069922230305 0 1 3 6 7 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 151141308637440 2 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                                      · exact Or.inr (fast10 113475624896545 0 1 9 8 5 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) (b6_0 G b0_6))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                                  · exact Or.inr (fast10 225930737185 0 1 9 8 4 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 76075051190305 0 1 9 11 10 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 113976713151265 0 1 2 7 6 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 186325437252385 0 1 2 7 6 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167497080971520 2 3 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11))
                      · exact Or.inr (fast10 169532396173345 0 1 9 5 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 149122968470305 0 1 2 3 6 7 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_0 G b0_9))
            · rcases e30 G with r3_6|b3_6
              · rcases e51 G with r6_11|b6_11
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 94559201144865 0 1 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 88551068808225 0 1 3 2 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e35 G with r3_11|b3_11
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 164334177296640 2 3 4 5 10 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) r6_11 (r11_2 G r2_11))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 165225362039040 2 3 4 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 95137971581985 0 1 3 2 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 167568236355840 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                  · exact Or.inr (fast10 517985420065 0 1 2 3 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 169833014493985 0 1 2 6 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169548134647585 0 1 9 8 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169549477906465 0 1 9 8 7 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169352579253025 0 1 2 4 5 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169356558353185 0 1 2 3 6 7 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 148805920170240 2 3 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
            · rcases e51 G with r6_11|b6_11
              · rcases e48 G with r6_8|b6_8
                · rcases e59 G with r9_11|b9_11
                  · rcases e38 G with r4_8|b4_8
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 128133457121280 3 4 5 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 123581394796545 0 5 4 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 132393778483200 3 5 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 123581392699425 0 1 4 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 132303934398720 2 3 4 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 132393776390400 2 3 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                        · exact Or.inr (fast10 169550117078305 0 1 9 8 2 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169833014493985 0 1 2 6 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169841602331425 0 1 2 6 7 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169768522888225 0 1 3 2 7 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 167569558544640 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                            · exact Or.inr (fast10 582410908705 0 1 3 2 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 129968299313185 0 1 9 8 5 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 169831605548065 0 1 3 2 4 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169904617894945 0 1 3 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169832762835745 0 1 2 7 6 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169326810575905 0 1 3 2 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e54 G with r7_10|b7_10
      · rcases e15 G with r1_7|b1_7
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 5524210348065 0 1 7 6 10 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
          · rcases e8 G with r0_10|b0_10
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 10338859057185 0 1 7 6 4 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
              · rcases e26 G with r2_10|b2_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 80634521352225 0 1 7 11 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 8835620497185 0 1 7 6 4 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 150634021404705 0 1 7 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 150634016166945 0 1 7 2 3 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 62673320835105 0 1 11 7 6 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 53440000579105 0 1 11 5 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 10476298002465 0 1 7 6 4 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 9896515172385 0 1 7 5 4 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 113799548453665 0 1 2 3 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 151322021331745 0 1 2 4 5 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 150664030543905 0 1 7 6 4 3 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 9931094126625 0 1 6 7 5 4 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 113546111813665 0 1 6 9 8 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 92868343497505 0 1 2 10 11 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
            · rcases e23 G with r2_7|b2_7
              · rcases e57 G with r8_11|b8_11
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 113548600746240 2 3 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 130396616597760 2 3 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 75881712656640 2 3 8 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e51 G with r6_11|b6_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 148473630446625 0 1 7 2 3 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 167568736538880 2 7 6 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                · exact Or.inr (fast10 169532365146145 0 1 9 6 7 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169831736541985 0 1 2 4 5 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169670376178465 0 1 2 3 9 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169737200288545 0 1 2 3 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e30 G with r3_6|b3_6
                  · rcases e43 G with r5_7|b5_7
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 5723421876480 2 3 9 8 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
                      · exact Or.inr (fast10 169840190186785 0 1 5 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169841633788705 0 1 2 5 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169767264600865 0 1 2 3 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169768338326305 0 1 2 7 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e27 G with r2_11|b2_11
          · rcases e58 G with r9_10|b9_10
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 165443549733120 2 3 4 6 7 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_2 G r2_11))
              · exact Or.inr (fast10 123515550894625 0 1 7 6 9 8 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 130086850857505 0 1 7 6 9 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
          · rcases e8 G with r0_10|b0_10
            · rcases e11 G with r1_3|b1_3
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 150652252925985 0 1 3 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 158699922852385 0 1 7 6 9 8 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_0 G b0_2))
              · rcases e40 G with r4_10|b4_10
                · rcases e58 G with r9_10|b9_10
                  · rcases e1 G with r0_3|b0_3
                    · rcases e38 G with r4_8|b4_8
                      · rcases e57 G with r8_11|b8_11
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 10194222719745 0 3 2 9 8 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 5940822155265 0 3 7 6 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 116029950992640 2 3 4 6 7 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_2 G r2_10))
                              · exact Or.inr (fast10 151003339950625 0 1 7 6 9 8 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (fast10 123515550894625 0 1 7 6 9 8 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (fast10 158699922852385 0 1 7 6 9 8 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 370247510305 0 1 7 6 9 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 130086850857505 0 1 7 6 9 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (fast10 130468230280225 0 1 3 2 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 169669267228705 0 1 7 6 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 113939196412705 0 1 2 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))

theorem b910_451 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (r3_10 : G.red 3 10) (b0_9 : G.blue 0 9) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (b5_8 : G.blue 5 8) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e15 G with r1_7|b1_7
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 167560481882145 0 1 7 3 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e23 G with r2_7|b2_7
        · rcases e57 G with r8_11|b8_11
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 167569021796385 0 1 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 6598002496545 0 1 7 2 3 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 161663978337825 0 1 10 6 7 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 92374418530560 2 3 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                  · exact Or.inr (fast10 74174091008545 0 1 10 11 5 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e46 G with r5_10|b5_10
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 167126664364065 0 1 7 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 164927557358625 0 1 7 2 3 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 88467874028065 0 1 5 4 11 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 149159925859105 0 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · rcases e6 G with r0_8|b0_8
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 113289225142305 0 1 7 6 4 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 7736115167265 0 1 7 6 4 5 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
              · exact Or.inr (fast10 113975555867425 0 1 2 3 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 663441659425 0 1 5 4 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e49 G with r6_9|b6_9
      · rcases e22 G with r2_6|b2_6
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 158619668608545 0 1 8 9 6 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
          · rcases e42 G with r5_6|b5_6
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 158331910190625 0 1 4 5 6 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 57763676098560 3 7 11 10 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_3 G r3_8))
                · rcases e47 G with r5_11|b5_11
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 109212587270400 2 3 10 8 9 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
                    · exact Or.inr (fast10 113610478623265 0 1 5 8 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130468230284065 0 1 2 3 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 727834702465 0 2 3 4 5 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 726730761505 0 1 7 6 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 370247506465 0 1 7 6 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · rcases e54 G with r7_10|b7_10
    · rcases e46 G with r5_10|b5_10
      · rcases e23 G with r2_7|b2_7
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 5787877843200 2 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
          · exact Or.inr (fast10 186397292315425 0 1 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 57763675115520 3 7 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 130331375308800 3 7 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
            · exact Or.inr (fast10 176542352430625 0 1 5 4 3 2 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_0 G b0_11))
      · rcases e39 G with r4_9|b4_9
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 148724349477120 2 3 8 9 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
          · rcases e51 G with r6_11|b6_11
            · rcases e48 G with r6_8|b6_8
              · rcases e18 G with r1_10|b1_10
                · rcases e4 G with r0_6|b0_6
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 74248592842785 0 1 10 11 7 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · exact Or.inr (fast10 186261012742945 0 1 2 7 6 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 225927657505 0 1 9 8 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 186324276753025 0 2 3 4 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186325437252385 0 1 2 7 6 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 113976713151265 0 1 2 7 6 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 186259855459105 0 1 2 3 4 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e30 G with r3_6|b3_6
      · rcases e49 G with r6_9|b6_9
        · rcases e22 G with r2_6|b2_6
          · rcases e48 G with r6_8|b6_8
            · rcases e53 G with r7_9|b7_9
              · rcases e42 G with r5_6|b5_6
                · rcases e23 G with r2_7|b2_7
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 95140291027200 2 3 6 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 7179361132800 2 3 6 5 4 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                      · exact Or.inr (fast10 130468230284065 0 1 2 3 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 186025775556385 0 1 9 5 4 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186300655551265 0 1 2 3 4 5 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185845505327905 0 1 2 4 5 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 185819733448225 0 1 5 4 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186232052384545 0 1 2 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 185819734565665 0 1 2 5 4 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_452 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (r3_10 : G.red 3 10) (b0_9 : G.blue 0 9) (b3_7 : G.blue 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e4 G with r0_6|b0_6
    · rcases e17 G with r1_9|b1_9
      · exact Or.inl (fast9 129968008876065 0 1 9 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
      · rcases e38 G with r4_8|b4_8
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 129761852739585 0 5 4 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
          · rcases e58 G with r9_10|b9_10
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 130105447821345 0 1 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 129761850642465 0 1 4 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e46 G with r5_10|b5_10
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 164941899505920 2 3 8 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 7093546656000 2 3 8 4 5 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 132574450295040 2 3 8 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 126471909998625 0 1 10 5 4 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 115664887418880 3 8 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_3 G r3_10))
                                  · rcases e52 G with r7_8|b7_8
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 129783230103585 0 1 6 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 111712108229185 0 2 3 1 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 123833631135265 0 1 6 7 3 2 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 88688930616865 0 1 5 4 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 74356178290465 0 1 10 11 6 7 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e51 G with r6_11|b6_11
                              · rcases e37 G with r4_7|b4_7
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 150849793167360 3 8 9 6 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10))
                                  · exact Or.inr (fast10 141465036719905 0 1 4 5 6 7 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 141464683439905 0 1 5 4 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 123799590683425 0 1 2 3 7 6 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 130396559786785 0 1 2 3 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 129757560963105 0 1 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 289468413985 0 1 8 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 161926827352320 2 3 10 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e52 G with r7_8|b7_8
                          · rcases e42 G with r5_6|b5_6
                            · rcases e53 G with r7_9|b7_9
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 113839519764480 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 9302954053665 0 1 6 5 4 8 9 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 94593484419105 0 1 6 7 11 10 3 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 73694550892800 2 3 10 11 7 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6))
                                        · exact Or.inr (fast10 131942563067425 0 1 3 7 6 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 132629723633185 0 1 6 7 3 2 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 111740289517345 0 1 4 5 10 11 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e24 G with r2_8|b2_8
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 131981747953920 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 129757555479585 0 1 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 727013864065 0 2 3 7 6 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 727013865505 0 1 3 7 6 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149159925855265 0 1 3 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 93086976865825 0 1 5 10 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 93048473155105 0 1 5 10 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 132630042395425 0 1 2 3 7 6 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_0 G b0_9))
            · rcases e51 G with r6_11|b6_11
              · rcases e47 G with r5_11|b5_11
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 123164787290145 0 1 3 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 106186495238400 2 3 8 4 5 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 113265138213120 2 3 8 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 115664886435840 3 8 9 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_3 G r3_10))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e14 G with r1_6|b1_6
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 113284113272865 0 1 6 4 5 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 113288408236065 0 1 6 4 5 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 161655397228800 2 3 10 6 7 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11))
                                    · exact Or.inr (fast10 95219433813025 0 1 3 2 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 10583931377185 0 1 6 7 3 2 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 9304252433185 0 1 2 3 7 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 60501212332065 0 1 11 5 4 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 111063718182945 0 1 8 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 289468413985 0 1 8 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 57520192260385 0 1 11 10 9 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
                · rcases e15 G with r1_7|b1_7
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 76447079227425 0 1 7 11 10 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · exact Or.inr (fast10 167608257102625 0 1 2 3 7 6 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                  · exact Or.inr (fast10 151321100829985 0 1 7 3 2 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
              · exact Or.inr (fast10 132561323967265 0 1 2 3 7 6 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_0 G b0_5))
        · rcases e46 G with r5_10|b5_10
          · rcases e49 G with r6_9|b6_9
            · rcases e14 G with r1_6|b1_6
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 167413621858560 2 3 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e8 G with r0_10|b0_10
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 150652202276385 0 1 6 8 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 10256491425825 0 1 3 8 9 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e42 G with r5_6|b5_6
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 133076965589025 0 1 4 5 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 10338041167905 0 1 6 5 4 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 7719189307425 0 1 6 7 8 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 10330520454945 0 1 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 98300040609825 0 1 6 7 11 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 129779203571745 0 1 6 4 5 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 123581781809185 0 1 5 4 8 9 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                                          · exact Or.inr (fast10 130293480178465 0 1 2 3 7 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 123696511075105 0 1 2 3 7 6 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 115745132838945 0 1 6 9 8 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 88688930616865 0 1 5 4 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 727300195105 0 1 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 150849793167360 3 8 9 6 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10))
                            · exact Or.inr (fast10 727300195105 0 1 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 141464683439905 0 1 5 4 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 167341932810240 3 8 9 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11))
                      · exact Or.inr (fast10 169621146994465 0 1 5 9 8 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169532564273185 0 1 9 5 4 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 726981432865 0 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e51 G with r6_11|b6_11
            · rcases e19 G with r1_11|b1_11
              · rcases e49 G with r6_9|b6_9
                · rcases e42 G with r5_6|b5_6
                  · rcases e35 G with r3_11|b3_11
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 53210509688865 0 1 11 3 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_0 G r0_6))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 53210476265505 0 1 11 3 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 53210477248545 0 1 11 3 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 53221238261025 0 1 11 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 167152949817360 1 4 5 6 7 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 60501207831585 0 1 11 2 3 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 58783220908065 0 1 11 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 111740289517345 0 1 4 5 10 11 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 60501207831585 0 1 11 2 3 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 93086976865825 0 1 5 10 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 7324269298465 0 1 2 3 7 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 95283857343265 0 1 2 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 727300195105 0 1 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e49 G with r6_9|b6_9
                · rcases e1 G with r0_3|b0_3
                  · rcases e53 G with r7_9|b7_9
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 132303833567265 0 1 6 8 9 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · exact Or.inr (fast10 726981432865 0 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57864221001505 0 1 11 10 5 4 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 57616992086305 0 1 11 10 5 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 132630042395425 0 1 2 3 7 6 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_0 G b0_9))
    · rcases e16 G with r1_8|b1_8
      · rcases e59 G with r9_11|b9_11
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 88250431045665 0 1 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e40 G with r4_10|b4_10
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 115965528576000 3 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10))
              · rcases e38 G with r4_8|b4_8
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 94848313401600 2 3 8 9 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 131955975032865 0 1 8 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 111065573179425 0 1 8 3 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 80480548880400 1 8 9 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_1 G r1_10))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 127033942483200 2 3 10 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 113608730345505 0 1 8 4 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 165216772227105 0 1 8 9 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 186325118502145 0 6 7 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 363368710945 0 1 2 8 9 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 131942848283425 0 1 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 149160764396545 0 6 7 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e27 G with r2_11|b2_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 123159882012705 0 1 8 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 164940795552000 2 3 8 7 6 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_2 G r2_11))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 165216772235520 2 3 8 9 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 517985420065 0 1 2 3 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 73669870519585 0 1 10 11 2 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 73669868422945 0 1 10 11 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 298940008225 0 1 5 9 8 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e27 G with r2_11|b2_11
              · rcases e38 G with r4_8|b4_8
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 165506652053760 2 3 5 4 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 162209187897600 2 3 10 7 6 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 162208103604480 2 3 10 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                        · exact Or.inr (fast10 7324270281505 0 1 2 3 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 149159924876065 0 1 2 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 298940008225 0 1 5 9 8 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 111053261539105 0 1 5 4 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e46 G with r5_10|b5_10
          · rcases e8 G with r0_10|b0_10
            · rcases e38 G with r4_8|b4_8
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 115463619101985 0 1 8 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 150647962140705 0 1 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 105916480390945 0 1 5 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 298940008225 0 1 5 9 8 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 169875393103105 0 6 7 3 2 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 167813808801025 0 6 7 3 2 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
      · exact Or.inr (fast10 290352170785 0 1 8 9 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_453 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (b3_10 : G.blue 3 10) (r0_11 : G.red 0 11) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e12 G with r1_4|b1_4
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 106069921861665 0 1 4 6 7 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 149079724326945 0 1 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 167148974702625 0 1 4 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 165507722575905 0 1 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
            · rcases e14 G with r1_6|b1_6
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 158909550845985 0 1 6 4 5 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 158909562316065 0 1 4 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151141308629025 0 1 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 11147172747265 0 9 8 5 4 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 727552828225 0 3 2 1 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e3 G with r0_5|b0_5
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 94572086034465 0 1 8 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 165507976331265 0 5 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
          · rcases e49 G with r6_9|b6_9
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 167569308975105 0 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 9085740554785 0 1 8 9 5 4 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 9141674547745 0 1 4 5 9 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · rcases e15 G with r1_7|b1_7
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 158910367425825 0 1 7 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 158364913201185 0 1 7 6 4 5 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 r8_11 (r11_0 G r0_11))
              · rcases e6 G with r0_8|b0_8
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 166061494566945 0 1 7 6 4 5 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 158910374019105 0 1 7 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 123734591864865 0 1 7 6 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 6151265613345 0 1 7 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 167569038508065 0 1 7 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 167126935762465 0 1 4 7 6 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                          · exact Or.inr (fast10 130468230157345 0 1 4 2 3 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e31 G with r3_7|b3_7
                        · rcases e19 G with r1_11|b1_11
                          · rcases e41 G with r4_11|b4_11
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 115964989734945 0 1 7 6 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 11429029845025 0 1 4 5 8 9 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 57829134200865 0 1 11 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 111776532742945 0 1 2 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 57763143112225 0 1 11 10 3 2 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                        · exact Or.inr (fast10 590149276705 0 1 4 2 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                · rcases e47 G with r5_11|b5_11
                  · rcases e53 G with r7_9|b7_9
                    · rcases e37 G with r4_7|b4_7
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 163862464722465 0 1 7 6 10 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 167569038508065 0 1 7 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 165507437494305 0 1 7 6 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 6159120754465 0 1 5 4 10 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 663443759905 0 1 2 4 5 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 662591206945 0 1 4 7 6 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 663694300705 0 1 4 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 130403805647905 0 1 4 2 3 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 130395217810465 0 1 4 2 3 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
        · rcases e57 G with r8_11|b8_11
          · rcases e51 G with r6_11|b6_11
            · rcases e29 G with r3_5|b3_5
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 141387726332160 2 3 5 4 6 7 8 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_9 G r9_11) (r9_2 G r2_9))
                · rcases e41 G with r4_11|b4_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 150664855691520 2 3 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 129779235037440 2 3 5 4 6 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_2 G r2_7))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 130332194181120 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 158909550845985 0 1 6 4 5 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 6151527753505 0 1 6 7 10 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 132393778483200 3 5 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
                    · exact Or.inr (fast10 148709764064545 0 1 7 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · rcases e47 G with r5_11|b5_11
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 88251249926400 2 3 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 158348305969185 0 1 3 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 127032321441825 0 1 10 6 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 158554464387105 0 1 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 78655182213120 3 4 5 11 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 164115104858145 0 1 8 9 10 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 164115104866560 2 3 8 9 10 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                                      · exact Or.inr (fast10 167413535898145 0 1 8 9 5 4 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 61061655232545 0 1 11 5 4 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 57177195108385 0 1 11 10 3 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 3953108469025 0 1 10 3 2 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 78654580592640 3 6 7 11 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8))
                            · exact Or.inr (fast10 7259308905505 0 1 7 2 3 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 662843110945 0 1 3 6 7 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e4 G with r0_6|b0_6
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 158348305969185 0 1 3 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 158554464387105 0 1 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e38 G with r4_8|b4_8
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 61869154920225 0 1 11 9 8 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 161655397220385 0 1 10 6 7 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 53083799315745 0 1 11 9 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e42 G with r5_6|b5_6
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 53294475313185 0 1 11 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 52802483484705 0 1 11 5 4 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                                              · exact Or.inr (fast10 6943506921505 0 1 4 5 9 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e5 G with r0_7|b0_7
                                              · exact Or.inl (fast9 106049593147425 0 1 8 4 5 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 4607049160225 0 1 9 10 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 5787629938465 0 1 8 9 10 3 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 6941550671905 0 1 7 6 9 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 7113282245665 0 1 7 2 3 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 161655397220385 0 1 10 6 7 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 88542516814080 2 3 4 5 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 106049341497600 2 3 8 4 5 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                                          · exact Or.inr (fast10 57519823750945 0 1 11 10 9 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 111276470042625 0 6 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
                                          · exact Or.inr (fast10 4606480963105 0 1 9 10 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 6943506921505 0 1 4 5 9 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 7113282245665 0 1 7 2 3 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 6941550671905 0 1 7 6 9 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 6943255263265 0 1 4 5 9 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 8131256027425 0 1 7 6 8 9 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                · rcases e48 G with r6_8|b6_8
                  · rcases e22 G with r2_6|b2_6
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 158911189496865 0 1 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 158555277645345 0 1 9 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 131956047356160 2 3 8 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 129757560971520 2 3 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 94572076111905 0 1 8 7 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167140632053025 0 1 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 158894294844705 0 1 8 3 2 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 111257914485025 0 1 9 7 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 131943985656865 0 1 3 2 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 9141674547745 0 1 4 5 9 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 113608478695680 2 3 8 4 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 129972304093440 2 3 9 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                        · exact Or.inr (fast10 130030143887905 0 1 8 9 3 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 9141674547745 0 1 4 5 9 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 167413541074465 0 1 8 9 4 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                          · exact Or.inr (fast10 132302179113505 0 1 4 8 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e16 G with r1_8|b1_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 149065503670305 0 1 8 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 7230694901025 0 1 8 3 2 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 92992602243105 0 1 8 10 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 148434953266465 0 1 7 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 141370832781345 0 1 8 5 4 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                              · exact Or.inr (fast10 132238559713825 0 1 7 9 8 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 130404392653840 1 7 6 2 3 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 149122146395425 0 1 7 6 2 3 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 92877214462480 1 2 3 10 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 94558883510305 0 1 7 6 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 130395217810465 0 1 4 2 3 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
  · rcases e14 G with r1_6|b1_6
    · rcases e29 G with r3_5|b3_5
      · exact Or.inl (fast9 158909550845985 0 1 6 4 5 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
      · rcases e7 G with r0_9|b0_9
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 158910619084065 0 1 6 7 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
          · rcases e41 G with r4_11|b4_11
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 149078370680865 0 1 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
              · rcases e51 G with r6_11|b6_11
                · rcases e19 G with r1_11|b1_11
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 88614889746465 0 1 6 7 11 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 149078365197345 0 1 6 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 88613815875105 0 1 6 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 186179087991040 2 6 7 8 9 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_2 G b2_11))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 141246760768545 0 1 6 2 3 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · exact Or.inr (fast10 186042248365840 1 5 9 8 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 57215952573985 0 1 11 10 3 2 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 131960021228065 0 1 5 8 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e15 G with r1_7|b1_7
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 149079187279905 0 1 7 6 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                · exact Or.inr (fast10 94560553564705 0 1 5 4 11 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 92950079353360 1 2 3 10 11 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
        · rcases e51 G with r6_11|b6_11
          · rcases e30 G with r3_6|b3_6
            · rcases e54 G with r7_10|b7_10
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 158910619084065 0 1 6 7 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                · rcases e47 G with r5_11|b5_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 128132604825600 3 6 7 10 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
                    · exact Or.inr (fast10 6225558529825 0 1 5 4 10 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 76594302445345 0 1 5 11 10 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 8424581784865 0 1 5 4 2 3 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 728119927585 0 1 2 4 5 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 111778788819745 0 1 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e1 G with r0_3|b0_3
      · rcases e19 G with r1_11|b1_11
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 59890181640225 0 1 11 7 6 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
          · exact Or.inr (fast10 7115051848720 1 5 4 2 3 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 186179087533840 1 6 7 8 9 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
      · exact Or.inr (fast10 434923677985 0 1 6 7 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))

theorem b910_454 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (_b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (b3_10 : G.blue 3 10) (r0_11 : G.red 0 11) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e38 G with r4_8|b4_8
    · rcases e6 G with r0_8|b0_8
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 167156704634145 0 1 7 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 167156711227425 0 1 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e2 G with r0_4|b0_4
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 167423043305505 0 1 7 9 8 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e18 G with r1_10|b1_10
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 167156710244385 0 1 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 132355124664865 0 1 5 6 7 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 167156710244385 0 1 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 132355124664865 0 1 5 6 7 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111566080590625 0 1 2 3 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 149095498147105 0 1 5 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 132375190477345 0 1 5 4 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · rcases e48 G with r6_8|b6_8
    · rcases e44 G with r5_8|b5_8
      · rcases e37 G with r4_7|b4_7
        · rcases e49 G with r6_9|b6_9
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 158765735411745 0 1 4 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 131956046373120 2 3 8 5 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
              · exact Or.inr (fast10 94835716552720 1 4 5 9 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
          · exact Or.inr (fast10 130294965556240 1 5 4 2 3 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 132354523044385 0 1 7 4 5 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · rcases e12 G with r1_4|b1_4
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 167155899524385 0 1 4 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · exact Or.inr (fast10 94848600274960 1 5 8 9 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 132375191460385 0 1 4 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_455 (_b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (r6_10 : G.red 6 10) (b1_2 : G.blue 1 2) (b2_4 : G.blue 2 4) (b3_10 : G.blue 3 10) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e16 G with r1_8|b1_8
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 148724349468705 0 1 8 9 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
      · rcases e42 G with r5_6|b5_6
        · rcases e53 G with r7_9|b7_9
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 113538946301985 0 1 8 9 7 11 10 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_0 G r0_5))
            · rcases e30 G with r3_6|b3_6
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 113538937454625 0 1 8 9 7 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e57 G with r8_11|b8_11
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 148805903458560 2 3 6 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 111640997540880 1 6 3 2 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151068814098465 0 1 6 3 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 167568203915520 2 3 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 92992065511680 2 3 8 10 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 111641001918480 1 6 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_1 G r1_8))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 123435370217505 0 1 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e52 G with r7_8|b7_8
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 496225370145 0 1 8 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e38 G with r4_8|b4_8
                                                · rcases e18 G with r1_10|b1_10
                                                  · exact Or.inl (fast9 73694550884385 0 1 10 11 7 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e6 G with r0_8|b0_8
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 111641014566945 0 1 6 4 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                        · rcases e43 G with r5_7|b5_7
                                                          · exact Or.inl (fast9 131981716488225 0 1 6 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                          · rcases e44 G with r5_8|b5_8
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 53228947832865 0 1 11 6 7 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                              · rcases e24 G with r2_8|b2_8
                                                                · rcases e1 G with r0_3|b0_3
                                                                  · exact Or.inl (fast9 442436524065 0 1 6 5 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                                                  · rcases e11 G with r1_3|b1_3
                                                                    · exact Or.inl (fast9 588501169185 0 1 3 2 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                                    · rcases e58 G with r9_10|b9_10
                                                                      · exact Or.inl (fast9 148885096169505 0 1 6 5 4 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                      · rcases e37 G with r4_7|b4_7
                                                                        · exact Or.inl (fast9 131981715505185 0 1 6 5 4 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                        · exact Or.inr (fast10 186368570831905 0 1 3 2 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 57754435343905 0 1 11 10 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                            · rcases e17 G with r1_9|b1_9
                                                              · exact Or.inl (fast9 244919338785 0 1 9 4 5 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                              · exact Or.inr (fast10 186040809187105 0 1 9 8 5 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                                                      · rcases e41 G with r4_11|b4_11
                                                        · exact Or.inl (fast9 105842381094945 0 1 8 9 7 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                                                        · exact Or.inr (fast10 111712108233505 0 1 2 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                    · rcases e15 G with r1_7|b1_7
                                                      · exact Or.inl (fast9 70803501023265 0 1 7 11 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 148434952283425 0 1 7 6 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 111639092937505 0 1 2 3 10 11 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 111641776636705 0 1 2 3 10 11 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 148805889822720 3 6 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
                                            · exact Or.inr (fast10 113252284794145 0 1 5 4 2 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 6015544214305 0 1 2 3 10 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 186094040680225 0 1 5 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 148436908533025 0 1 5 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 11293451917345 0 1 5 9 8 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 185819162904385 0 4 5 1 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 111630505100065 0 1 2 3 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · rcases e41 G with r4_11|b4_11
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 158619708760320 2 3 8 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                  · exact Or.inr (fast10 113252536452385 0 1 5 4 2 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 113252537565985 0 1 2 5 4 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e4 G with r0_6|b0_6
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 92784338337825 0 1 8 10 11 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_0 G r0_6))
              · exact Or.inr (fast10 149055232828705 0 1 5 4 2 3 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_0 G b0_7))
            · exact Or.inr (fast10 186093187532545 0 6 7 9 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e59 G with r9_11|b9_11
          · rcases e15 G with r1_7|b1_7
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 6005246656545 0 1 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · rcases e12 G with r1_4|b1_4
                · rcases e41 G with r4_11|b4_11
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 106069921861665 0 1 4 6 7 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 57214954014480 1 4 11 10 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_1 G r1_8))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 132393239642145 0 1 7 6 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · exact Or.inr (fast10 186033912186625 0 8 9 5 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 111053518619425 0 1 2 3 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 185818056853345 0 7 6 5 4 1 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185818343180065 0 1 7 6 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 111534554497825 0 1 2 3 10 11 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 186105233573665 0 1 8 9 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e16 G with r1_8|b1_8
    · rcases e5 G with r0_7|b0_7
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 148449475756065 0 1 8 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
        · exact Or.inr (fast10 186178245920545 0 1 5 8 9 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e48 G with r6_8|b6_8
        · rcases e52 G with r7_8|b7_8
          · rcases e49 G with r6_9|b6_9
            · rcases e59 G with r9_11|b9_11
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 94572086034465 0 1 8 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e44 G with r5_8|b5_8
                  · rcases e14 G with r1_6|b1_6
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 88404444905505 0 1 6 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 88404435965985 0 1 6 7 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150660797693985 0 1 6 4 5 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 113633073825825 0 1 6 7 9 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_0 G r0_8))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 132393776381985 0 1 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e30 G with r3_6|b3_6
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 129783230103585 0 1 6 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 132392417248545 0 1 6 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e51 G with r6_11|b6_11
                                                · rcases e18 G with r1_10|b1_10
                                                  · exact Or.inl (fast9 73707376637985 0 1 10 11 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 141258873910305 0 1 3 2 6 7 9 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                                      · rcases e28 G with r3_4|b3_4
                                                        · exact Or.inl (fast9 131964636176640 2 3 4 5 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                                        · rcases e38 G with r4_8|b4_8
                                                          · rcases e42 G with r5_6|b5_6
                                                            · rcases e40 G with r4_10|b4_10
                                                              · exact Or.inl (fast9 111641014566945 0 1 6 4 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                              · rcases e7 G with r0_9|b0_9
                                                                · exact Or.inl (fast9 149078365197345 0 1 6 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                                · rcases e31 G with r3_7|b3_7
                                                                  · exact Or.inl (fast9 123735373796385 0 1 6 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                                  · rcases e4 G with r0_6|b0_6
                                                                    · rcases e15 G with r1_7|b1_7
                                                                      · exact Or.inl (fast9 70739067701025 0 1 7 11 9 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                                      · exact Or.inr (fast10 186230596125985 0 1 7 3 2 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                                    · exact Or.inr (fast10 3713440974625 0 1 10 4 5 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 3713695958305 0 1 10 3 2 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 186324279968545 0 1 2 3 4 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 185818059068545 0 7 6 2 3 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 148436910629665 0 1 2 4 5 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 53091542433825 0 1 11 9 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 57177447761185 0 1 11 10 2 4 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_0 G b0_7))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 131964636176640 2 3 4 5 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 75905863026465 0 1 7 11 10 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 186093154961185 0 1 7 9 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 11340445161505 0 1 5 4 9 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 176405200913185 0 1 2 3 5 4 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186032218998625 0 8 9 4 5 1 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 111630506083105 0 1 2 3 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 186186835724065 0 1 5 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818057967425 0 7 6 1 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186178245920545 0 1 5 8 9 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e43 G with r5_7|b5_7
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 92373631115520 2 3 8 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6))
                  · exact Or.inr (fast10 94835716421665 0 1 5 9 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 111534405075745 0 1 2 3 10 11 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 186092936857345 0 7 6 9 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186105771427585 0 7 8 9 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186178829977345 0 7 6 8 9 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 186105234556705 0 1 8 9 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_456 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (b6_10 : G.blue 6 10) (r7_9 : G.red 7 9) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · exact Or.inl (fast9 57610410205440 2 3 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
  · rcases e9 G with r0_11|b0_11
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 158773465546785 0 1 4 6 7 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
      · rcases e31 G with r3_7|b3_7
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 167157243797505 0 5 4 6 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e59 G with r9_11|b9_11
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 165507157463040 3 7 6 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e33 G with r3_9|b3_9
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 167569560637440 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 167569273147425 0 1 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 115964989743360 2 3 7 6 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e6 G with r0_8|b0_8
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 123734870863905 0 1 3 7 6 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 167568736277505 0 7 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 161990715113505 0 1 10 8 9 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                        · rcases e17 G with r1_9|b1_9
                                          · exact Or.inl (fast9 132187366490145 0 1 9 7 6 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 106142119522305 0 7 6 4 5 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 132187366498560 2 3 9 7 6 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 158546151359745 0 8 9 3 2 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 167350844261665 0 1 9 8 2 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 130395301491745 0 1 3 2 6 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 158545874468865 0 8 9 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 131944237315105 0 1 3 2 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 111276563308800 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 113903125401600 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                                    · exact Or.inr (fast10 130404963058465 0 1 2 7 6 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 130396375221025 0 1 2 7 6 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 10266989496865 0 1 4 5 9 8 7 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 75868292749345 0 1 4 11 10 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
                          · exact Or.inr (fast10 111051557804065 0 1 7 6 10 11 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e48 G with r6_8|b6_8
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 165507370075425 0 1 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 158910400972065 0 1 7 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 158344829878305 0 1 8 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 158360618237985 0 1 7 6 4 5 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 130039681646625 0 1 7 9 8 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                                      · exact Or.inr (fast10 76454723548705 0 1 4 11 10 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 10329568540705 0 1 4 5 8 9 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_0 G b0_6))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 158910405476385 0 1 7 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 7986904847905 0 1 8 9 3 2 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                          · exact Or.inr (fast10 10266995606305 0 1 2 3 9 8 7 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_0 G b0_5))
                      · exact Or.inr (fast10 6077483817505 0 1 4 5 10 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e47 G with r5_11|b5_11
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 158618888904960 2 3 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                          · exact Or.inr (fast10 111670032631585 0 1 7 6 10 11 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_0 G b0_5))
                        · exact Or.inr (fast10 111601310013985 0 1 7 6 10 11 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 151075485340705 0 1 4 2 3 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
            · rcases e15 G with r1_7|b1_7
              · rcases e30 G with r3_6|b3_6
                · rcases e23 G with r2_7|b2_7
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 158360618237985 0 1 7 6 4 5 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167569541578785 0 1 6 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 92801417677345 0 1 6 10 11 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (fast10 130330793301025 0 1 4 2 3 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113595849574945 0 1 4 5 9 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 113593433692705 0 1 4 5 9 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111532592138785 0 1 7 6 10 11 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · rcases e47 G with r5_11|b5_11
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 158618888896545 0 1 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 160817912152065 0 10 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 11285182838305 0 1 8 9 5 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 94560269343265 0 1 4 5 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e16 G with r1_8|b1_8
      · rcases e31 G with r3_7|b3_7
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 87975553155105 0 1 8 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 92373875515425 0 1 8 10 11 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e23 G with r2_7|b2_7
              · rcases e33 G with r3_9|b3_9
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 5723453333760 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150922734884385 0 1 8 9 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 92374418530560 2 3 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 92374160140065 0 1 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e11 G with r1_3|b1_3
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 314984309520 1 3 2 9 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_1 G r1_8))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 113903874880545 0 1 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 111276026008080 1 2 9 8 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_1 G r1_3))
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 148805852869665 0 1 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 131944237318945 0 1 2 3 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 11027486163745 0 1 2 3 4 5 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 57816820097280 2 3 11 10 8 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                                · exact Or.inr (fast10 186324279964705 0 1 3 2 4 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 148462311317760 2 3 6 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 148461249073185 0 1 4 6 7 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 92786057582625 0 1 8 10 11 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 289214533665 0 1 8 9 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 169904617772065 0 1 4 2 3 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 167569529180160 3 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                    · exact Or.inr (fast10 186115837403905 0 3 2 9 8 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186188848694305 0 1 5 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e24 G with r2_8|b2_8
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151060173837345 0 1 8 2 3 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 74296614846480 1 8 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 132187819099425 0 1 9 3 2 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (fast10 186032352228865 0 8 9 5 4 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186113955231265 0 1 5 9 8 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186023762294305 0 1 9 5 4 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e48 G with r6_8|b6_8
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 148449444307200 2 3 8 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e49 G with r6_9|b6_9
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 57610930233600 2 3 11 10 8 9 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_7 (r7_2 G r2_7))
                          · exact Or.inr (fast10 186094361915905 0 2 3 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186298639082785 0 1 5 4 2 3 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 4979564780065 0 1 5 10 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186259984110625 0 1 5 2 3 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e11 G with r1_3|b1_3
                · rcases e24 G with r2_8|b2_8
                  · rcases e17 G with r1_9|b1_9
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 129766145405985 0 1 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 113903942180880 1 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 185819481789985 0 1 5 4 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186025641313825 0 1 9 5 4 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186115834250785 0 1 5 9 8 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185819481658945 0 4 5 1 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e23 G with r2_7|b2_7
        · rcases e30 G with r3_6|b3_6
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 7179362115840 2 3 6 4 5 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 148805903458560 2 3 6 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 167569529180160 3 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                · exact Or.inr (fast10 186107247788065 0 1 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186105367393825 0 1 8 9 5 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186107246413345 0 1 8 9 5 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
end WildCycles.Offset
