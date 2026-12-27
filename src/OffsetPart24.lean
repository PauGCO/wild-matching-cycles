import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_498 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r6_8 : G.red 6 8) (r9_10 : G.red 9 10) (r8_11 : G.red 8 11) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 5787877843200 2 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
    · rcases e8 G with r0_10|b0_10
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 9917189014305 0 1 2 3 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
        · rcases e15 G with r1_7|b1_7
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 5787877842960 1 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 8285870948385 0 1 7 6 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 116029414244385 0 1 7 6 4 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 106215892271905 0 1 2 3 7 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e59 G with r9_11|b9_11
            · rcases e6 G with r0_8|b0_8
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 151139986440225 0 1 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 130330838433825 0 1 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 9917189010465 0 1 3 2 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 4645130215680 2 3 9 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 10120394637345 0 1 9 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 9905073649665 0 8 7 6 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 9914236216065 0 3 2 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 59412288145185 0 1 11 4 5 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 130330838442240 2 3 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 150647143276800 2 3 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 98146563006720 2 3 8 9 11 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10))
                                              · exact Or.inr (fast10 94560017685025 0 1 4 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 94559132949025 0 1 6 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 148711534646800 1 4 5 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                            · exact Or.inr (fast10 88511817882145 0 1 6 7 11 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 62968625045760 2 3 11 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 151004343634465 0 1 4 5 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 141108739021345 0 1 4 5 9 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e41 G with r4_11|b4_11
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 129781619523585 0 7 6 4 5 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 62968625045760 2 3 11 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 167497823356705 0 1 4 5 9 8 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · exact Or.inr (fast10 88550472550945 0 1 6 7 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 141036428097040 1 4 5 9 8 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
              · rcases e41 G with r4_11|b4_11
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 115809557348385 0 1 6 8 9 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 662591451745 0 2 3 7 6 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 106215892271905 0 1 2 3 7 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e30 G with r3_6|b3_6
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 10475512553505 0 1 5 4 6 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                · rcases e4 G with r0_6|b0_6
                  · rcases e44 G with r5_8|b5_8
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 10475498975265 0 1 3 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 10475465421825 0 6 3 2 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 111063714531105 0 1 8 5 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_0 G r0_6))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 7711771084065 0 1 8 3 2 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 8124081653025 0 1 8 3 2 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 7711169789985 0 1 8 3 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 6610113545505 0 1 8 3 2 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · exact Or.inr (fast10 130292943308065 0 1 7 3 2 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 130293295612705 0 1 2 7 6 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 113595446958625 0 1 4 5 9 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e41 G with r4_11|b4_11
                              · rcases e54 G with r7_10|b7_10
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 10119052480545 0 1 9 8 3 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 10475463206145 0 6 4 5 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 150654605813505 0 6 4 5 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 73697501478945 0 1 10 11 4 5 8 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_3 G r3_8) r3_6 (r6_0 G r0_6))
                                        · exact Or.inr (fast10 169541691078160 1 8 9 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 113595446958625 0 1 4 5 9 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 123435218278945 0 1 8 9 5 4 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113595849574945 0 1 4 5 9 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                    · exact Or.inr (fast10 123581245921825 0 1 4 5 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 165442196087040 2 3 6 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_2 G r2_11))
                    · exact Or.inr (fast10 105899301766945 0 1 4 5 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 105898731346465 0 1 4 5 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
      · rcases e25 G with r2_9|b2_9
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 76497803485440 2 3 8 11 10 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_2 G r2_9))
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 57827562758400 2 3 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
            · exact Or.inr (fast10 169670372196385 0 1 4 5 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169670539965985 0 1 4 5 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e22 G with r2_6|b2_6
    · rcases e8 G with r0_10|b0_10
      · rcases e35 G with r3_11|b3_11
        · exact Or.inl (fast9 59734564020480 2 3 11 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6))
        · rcases e49 G with r6_9|b6_9
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 151075558536225 0 1 3 2 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e52 G with r7_8|b7_8
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 10477123141665 0 1 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                · rcases e4 G with r0_6|b0_6
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 62690794340385 0 1 11 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 7177852157985 0 1 7 4 5 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 10477123150080 2 3 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 5942242648320 2 3 4 5 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 10120646295585 0 1 9 8 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 9914487874305 0 3 2 8 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 9914487866145 0 1 2 8 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 116029385867265 0 6 7 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 148678956622080 2 3 9 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 10193627185185 0 1 6 9 8 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 88477456701985 0 1 6 7 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 94560269343265 0 1 4 5 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 10193627185185 0 1 6 9 8 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 589542349345 0 1 6 7 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 151002464614945 0 1 4 5 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 53293034609185 0 1 11 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 141109443653665 0 1 4 5 9 8 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 141108739021345 0 1 4 5 9 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 141083069880865 0 1 4 5 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 169696309768225 0 1 4 5 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 371670088225 0 1 4 5 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))

theorem b910_499 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r6_8 : G.red 6 8) (r9_10 : G.red 9 10) (r8_11 : G.red 8 11) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e16 G with r1_8|b1_8
    · rcases e30 G with r3_6|b3_6
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 92371989061665 0 1 8 10 11 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · rcases e24 G with r2_8|b2_8
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 111340987379745 0 1 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e51 G with r6_11|b6_11
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 113838177603600 1 5 4 6 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 111338572050465 0 1 8 9 10 11 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 131980088010000 1 6 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 132585690776865 0 1 6 3 2 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151075524986145 0 1 6 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 113838146146320 1 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 148868985557025 0 1 6 7 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 88549378713360 1 6 4 5 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                      · rcases e49 G with r6_9|b6_9
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167632623912225 0 1 6 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e43 G with r5_7|b5_7
                                            · exact Or.inl (fast9 9445762801920 2 3 6 7 5 4 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9))
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 132255766832400 1 6 7 9 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                              · rcases e32 G with r3_8|b3_8
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 148885091665185 0 1 6 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                  · rcases e20 G with r2_4|b2_4
                                                    · exact Or.inl (fast9 113838141953040 1 6 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                                    · exact Or.inr (fast10 130405950038785 0 3 2 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 176504101365025 0 1 4 5 2 3 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 113838141953040 1 6 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                          · exact Or.inr (fast10 169739377976065 0 3 2 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 95284931080705 0 2 3 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 113838147252240 1 6 3 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 130330816365840 1 6 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                      · exact Or.inr (fast10 88405463767585 0 1 4 5 11 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 130470373426465 0 1 4 5 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 169769325310465 0 2 3 4 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 111739752646945 0 1 4 5 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e52 G with r7_8|b7_8
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 57197817504000 2 3 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 132587049918720 2 3 4 6 7 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                            · exact Or.inr (fast10 94559132096545 0 1 6 7 11 10 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e26 G with r2_10|b2_10
                            · rcases e33 G with r3_9|b3_9
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 10476872474880 2 3 4 5 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 148885628536080 1 7 6 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 148859422528545 0 1 8 2 3 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 98436460519680 2 3 4 5 11 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) r6_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 111274140115200 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 150646095762465 0 1 8 2 3 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 169325957165665 0 2 3 7 6 1 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 92940411116065 0 1 5 10 11 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 151004343634465 0 1 4 5 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 434923674145 0 1 6 7 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e44 G with r5_8|b5_8
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 63252057104640 2 3 11 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 95108889970465 0 1 6 7 11 10 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 516530263585 0 1 6 7 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 95177608202785 0 1 6 7 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 111052943759905 0 1 4 5 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e4 G with r0_6|b0_6
            · rcases e17 G with r1_9|b1_9
              · rcases e18 G with r1_10|b1_10
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 92374160140065 0 1 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 70381787960865 0 1 8 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 92372013180705 0 1 8 10 11 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 92372020518945 0 1 8 10 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 132572829253665 0 1 8 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 92992601874465 0 1 8 10 11 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 111640968366625 0 1 4 5 10 11 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111778407319585 0 1 4 5 10 11 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 74321466779425 0 1 10 11 7 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
              · exact Or.inr (fast10 150858320864545 0 1 9 8 2 3 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
            · exact Or.inr (fast10 371955304225 0 1 4 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 130032287652385 0 1 8 9 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e52 G with r7_8|b7_8
    · rcases e17 G with r1_9|b1_9
      · rcases e22 G with r2_6|b2_6
        · rcases e6 G with r0_8|b0_8
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 4627417792545 0 1 9 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e14 G with r1_6|b1_6
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 113838164017185 0 1 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 4645124593185 0 1 9 10 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e38 G with r4_8|b4_8
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 4627407869985 0 1 9 10 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 132187366098465 0 1 9 7 6 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 113838163034145 0 1 6 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 92591055992865 0 1 9 10 11 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                                  · exact Or.inr (fast10 146237634602785 0 1 4 5 10 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 167495139031585 0 1 4 5 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                            · exact Or.inr (fast10 167127466342945 0 1 4 5 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148794853530145 0 1 4 8 9 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 132286607759905 0 1 4 5 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 4645124593185 0 1 9 10 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                · exact Or.inr (fast10 92360715874945 0 2 3 10 11 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e40 G with r4_10|b4_10
            · rcases e14 G with r1_6|b1_6
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 8131507126305 0 1 6 7 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · rcases e25 G with r2_9|b2_9
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 6004414912545 0 1 6 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 8349455631120 1 6 2 3 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167568199402785 0 1 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 130395274555920 1 2 3 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 113912473207585 0 1 2 3 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111712103790625 0 1 4 5 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 113912255107105 0 1 6 7 3 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 95220507554305 0 2 3 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 111052977306145 0 1 4 5 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
      · rcases e25 G with r2_9|b2_9
        · rcases e30 G with r3_6|b3_6
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 132585696272640 2 3 6 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
            · exact Or.inr (fast10 129967863142945 0 1 9 8 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e4 G with r0_6|b0_6
          · rcases e30 G with r3_6|b3_6
            · rcases e40 G with r4_10|b4_10
              · rcases e16 G with r1_8|b1_8
                · rcases e24 G with r2_8|b2_8
                  · rcases e51 G with r6_11|b6_11
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 5523482380065 0 1 5 4 10 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 113263750152225 0 1 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 148448185024545 0 1 8 7 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 131954381509665 0 1 8 2 3 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                            · exact Or.inr (fast10 132149174490145 0 1 9 2 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111052943759905 0 1 4 5 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 93086440126480 1 4 5 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 130032287652385 0 1 8 9 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 129950682552865 0 1 9 5 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 141083673851425 0 1 4 5 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 141108739021345 0 1 4 5 9 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_500 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r0_7 : G.red 0 7) (b2_9 : G.blue 2 9) (b3_8 : G.blue 3 8) (r5_11 : G.red 5 11) (b9_10 : G.blue 9 10) (r1_11 : G.red 1 11) (b2_8 : G.blue 2 8) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · exact Or.inl (fast9 52779047811105 0 1 11 6 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
  · rcases e41 G with r4_11|b4_11
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 123147858101025 0 1 2 3 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 123371196383265 0 1 9 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
        · rcases e12 G with r1_4|b1_4
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 70371299780385 0 1 4 11 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 123354016530465 0 1 9 3 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e40 G with r4_10|b4_10
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 92361533386785 0 1 4 10 11 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e3 G with r0_5|b0_5
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 158554464387105 0 1 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 148657501765665 0 1 9 8 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 123147856860705 0 1 4 5 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 129744926748705 0 1 3 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 167633982863905 0 1 3 6 7 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 123371197366305 0 1 9 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 516564804385 0 1 2 7 6 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 8286696915745 0 1 2 3 6 7 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                    · exact Or.inr (fast10 186398443332385 0 1 2 7 6 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e8 G with r0_10|b0_10
                  · rcases e43 G with r5_7|b5_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 150856522924065 0 1 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 150634508808225 0 1 4 6 7 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 150840448253985 0 1 9 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 57894420947200 2 3 11 10 4 5 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 88186825408545 0 1 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 94783930835200 2 3 9 8 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 88186825408545 0 1 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e15 G with r1_7|b1_7
                        · rcases e31 G with r3_7|b3_7
                          · rcases e3 G with r0_5|b0_5
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 94560420333345 0 1 4 5 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 362766630945 0 1 4 8 9 6 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 158537250005025 0 1 9 6 7 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186186840163105 0 1 2 3 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 11438664516385 0 1 2 7 6 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 132310773613345 0 1 2 3 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 169841596064545 0 1 2 6 7 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11438312215585 0 1 7 2 3 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11437557240865 0 1 6 2 3 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
          · rcases e50 G with r6_10|b6_10
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 123354016530465 0 1 9 3 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e46 G with r5_10|b5_10
                · rcases e9 G with r0_11|b0_11
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 7922476449825 0 1 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 158554463957025 0 1 9 8 7 6 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_5 r5_11 (r11_0 G r0_11))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 70577459392545 0 1 9 11 4 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 130313607158305 0 1 4 5 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 436346255905 0 1 4 5 8 9 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186388700165665 0 1 4 5 8 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 88186825408545 0 1 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 113820932741665 0 1 4 5 8 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 8132927621665 0 1 4 5 8 9 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
    · rcases e13 G with r1_5|b1_5
      · rcases e43 G with r5_7|b5_7
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 129744925377825 0 1 5 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 123371197366305 0 1 9 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · rcases e11 G with r1_3|b1_3
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 92361533632545 0 1 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 87963487122465 0 1 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e49 G with r6_9|b6_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 88470290706465 0 1 3 5 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 129744926748705 0 1 3 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 517917192225 0 1 3 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 123147859080225 0 1 3 2 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 95146532155425 0 1 3 5 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 113475591340065 0 1 9 8 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 129744880284705 0 1 3 2 6 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_0 G r0_7))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 113252253057825 0 1 2 3 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e4 G with r0_6|b0_6
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 113458411487265 0 1 9 3 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 130128929112865 0 1 2 3 9 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
                                              · exact Or.inr (fast10 5534509318945 0 1 2 3 10 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 129786137039905 0 1 7 2 3 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 151067006349345 0 1 3 5 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 509361533985 0 1 3 2 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 74176640581665 0 1 10 11 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e4 G with r0_6|b0_6
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 123508632977505 0 4 5 8 9 1 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 3325724096545 0 1 10 6 7 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 3335485080865 0 1 10 3 2 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 5940822149665 0 1 7 6 10 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e16 G with r1_8|b1_8
                                          · rcases e53 G with r7_9|b7_9
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 151046873874465 0 1 4 5 7 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e10 G with r1_2|b1_2
                                                · exact Or.inl (fast9 552294826785 0 1 2 3 5 4 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                                · rcases e2 G with r0_4|b0_4
                                                  · exact Or.inl (fast9 123434516938785 0 1 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 167148970984225 0 1 2 3 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 113952331997440 2 3 8 5 4 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9))
                                          · exact Or.inr (fast10 113265137224225 0 1 8 5 4 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 8819300342305 0 1 4 5 8 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 5532798065185 0 1 7 6 10 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 131963994675745 0 1 6 7 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150856554381345 0 1 9 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 52779047814945 0 1 11 6 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 76448960569600 2 5 4 11 10 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
                            · exact Or.inr (fast10 169768330473985 0 2 3 7 6 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 113815178256640 2 3 8 5 4 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 111341281419520 2 3 8 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
              · rcases e3 G with r0_5|b0_5
                · rcases e2 G with r0_4|b0_4
                  · rcases e45 G with r5_9|b5_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 88186825408545 0 1 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 123370092429345 0 1 9 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151046002573425 0 7 6 4 5 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 123508632977505 0 4 5 8 9 1 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 169351910536225 0 1 3 2 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11035221701665 0 1 3 2 7 6 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 150993877023265 0 1 3 8 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 129968218570785 0 1 9 8 6 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 8286435423265 0 1 3 2 7 6 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · exact Or.inr (fast10 167157275702305 0 1 3 2 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                · exact Or.inr (fast10 148867872535585 0 1 3 2 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · rcases e48 G with r6_8|b6_8
          · rcases e30 G with r3_6|b3_6
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 129744925377825 0 1 5 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150856522555425 0 1 9 8 6 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e12 G with r1_4|b1_4
                  · rcases e7 G with r0_9|b0_9
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 653427884145 0 7 6 3 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 169339294074145 0 1 8 3 2 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169476733027585 0 9 8 3 2 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 11649297905185 0 1 4 5 7 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 132668374524160 2 3 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
          · exact Or.inr (fast10 151334588719360 2 3 8 6 7 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
      · exact Or.inr (fast10 95073399511585 0 1 5 4 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_501 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r0_7 : G.red 0 7) (b2_9 : G.blue 2 9) (b3_8 : G.blue 3 8) (r5_11 : G.red 5 11) (b9_10 : G.blue 9 10) (r1_11 : G.red 1 11) (b2_8 : G.blue 2 8) (b6_11 : G.blue 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e43 G with r5_7|b5_7
    · rcases e15 G with r1_7|b1_7
      · rcases e26 G with r2_10|b2_10
        · exact Or.inl (fast9 129744791291265 0 4 5 3 2 10 11 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_0 G r0_7))
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 57177161551905 0 1 11 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 88186825408545 0 1 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e31 G with r3_7|b3_7
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 225845870625 0 1 9 8 6 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 52779115041825 0 1 11 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 57177112215585 0 1 11 10 6 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 53147943370785 0 1 11 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 57176623767585 0 1 11 10 5 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 53148480110625 0 1 11 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 73669298184225 0 1 10 11 5 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 589827366945 0 1 4 6 7 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 276894930465 0 1 5 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 208715334945 0 1 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 73711932213025 0 1 10 11 6 7 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_8 (b8_0 G b0_8))
                                      · exact Or.inr (fast10 74248794184225 0 1 10 11 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 8818699704865 0 1 6 7 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 131962974280225 0 1 5 4 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 5533902019105 0 1 4 5 10 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e40 G with r4_10|b4_10
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 113252119364385 0 1 2 3 5 11 10 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_0 G r0_7))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 57176909770785 0 1 11 10 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 52779112945185 0 1 11 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 167568322331425 0 1 2 4 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 224689485345 0 1 9 8 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 148724673552640 2 3 8 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                          · exact Or.inr (fast10 113950944928000 2 3 8 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9))
                      · exact Or.inr (fast10 186381522837760 2 3 8 6 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e18 G with r1_10|b1_10
                · rcases e11 G with r1_3|b1_3
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 87963487122465 0 1 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 371921989665 0 1 3 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 74109800742945 0 1 10 11 5 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 73667419137825 0 1 10 11 5 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 371385249825 0 1 3 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 111053229207585 0 1 3 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e13 G with r1_5|b1_5
                                    · rcases e21 G with r2_5|b2_5
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 208176502305 0 1 9 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · rcases e42 G with r5_6|b5_6
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 619068028545 0 7 6 4 5 2 3 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_9 (r9_0 G r0_9))
                                              · rcases e14 G with r1_6|b1_6
                                                · rcases e10 G with r1_2|b1_2
                                                  · rcases e35 G with r3_11|b3_11
                                                    · exact Or.inl (fast9 87963487126305 0 1 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e16 G with r1_8|b1_8
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 6599625622305 0 1 2 3 5 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                        · exact Or.inr (fast10 113976705298945 0 2 3 7 6 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 151334900749345 0 1 8 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 151351795401505 0 1 2 3 7 6 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 130468272428065 0 1 6 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 186398163738880 2 3 7 6 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                        · exact Or.inr (fast10 151342641783040 2 3 7 6 8 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
                                      · exact Or.inr (fast10 148868744945920 2 3 7 6 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                                    · exact Or.inr (fast10 131962974280225 0 1 5 4 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 95284729749760 2 3 7 6 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 52779112945185 0 1 11 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                  · exact Or.inr (fast10 113903690332705 0 1 3 7 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                · exact Or.inr (fast10 109150268856865 0 1 10 9 8 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 95074268518945 0 1 7 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 52779112945185 0 1 11 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
      · exact Or.inr (fast10 111340712239360 2 3 8 9 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
  · rcases e43 G with r5_7|b5_7
    · rcases e11 G with r1_3|b1_3
      · rcases e37 G with r4_7|b4_7
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 111053098202145 0 1 3 2 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
          · rcases e44 G with r5_8|b5_8
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 225760012065 0 1 9 8 5 3 2 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_0 G r0_7))
              · rcases e15 G with r1_7|b1_7
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 225893705505 0 1 9 8 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 94560554790945 0 1 3 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 87963487122465 0 1 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 92361533632545 0 1 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 113475591340065 0 1 9 8 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 370599800865 0 1 3 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 590394765345 0 1 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 132604263285505 0 4 2 3 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 436346499105 0 1 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167278075510800 1 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                    · exact Or.inr (fast10 132167317476865 0 4 9 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 10475596440865 0 1 5 4 2 3 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
                      · exact Or.inr (fast10 150995598979585 0 2 3 8 9 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (fast10 94588937865505 0 1 7 6 11 10 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
            · rcases e23 G with r2_7|b2_7
              · rcases e14 G with r1_6|b1_6
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 92361533632545 0 1 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 106135408607265 0 1 6 4 5 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150634442929185 0 1 3 2 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 52779079268385 0 1 11 5 4 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 95073473278465 0 2 3 6 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 97264701839905 0 1 7 6 11 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 74184379728385 0 2 10 11 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 75900722509345 0 1 6 11 10 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 95074278572545 0 2 7 6 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 130105700135425 0 2 3 8 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
      · rcases e23 G with r2_7|b2_7
        · rcases e42 G with r5_6|b5_6
          · rcases e37 G with r4_7|b4_7
            · rcases e46 G with r5_10|b5_10
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 225760868385 0 1 9 8 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                · rcases e31 G with r3_7|b3_7
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 52779079272225 0 1 11 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 113838192735265 0 1 3 2 6 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                  · exact Or.inr (fast10 113903690332705 0 1 3 7 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e52 G with r7_8|b7_8
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 208648108065 0 1 9 6 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 132285103485985 0 1 3 2 9 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_6 G b6_9) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 131960028147745 0 1 3 8 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 129766397719585 0 1 3 2 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
          · exact Or.inr (fast10 129763991237665 0 1 3 2 8 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 130105699482145 0 1 3 8 9 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
    · exact Or.inr (fast10 111070129304065 0 2 3 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))

theorem b910_502 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r0_7 : G.red 0 7) (b2_9 : G.blue 2 9) (b3_8 : G.blue 3 8) (r5_11 : G.red 5 11) (b9_10 : G.blue 9 10) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e44 G with r5_8|b5_8
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 113475591340065 0 1 9 8 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
      · rcases e55 G with r7_11|b7_11
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 225357422625 0 1 9 8 5 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e21 G with r2_5|b2_5
            · rcases e45 G with r5_9|b5_9
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150841134703905 0 1 9 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 150785300129040 1 9 8 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 225893709345 0 1 9 8 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 225760872225 0 1 9 8 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 57763099731745 0 1 11 10 6 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
              · exact Or.inr (fast10 57745845413665 0 1 11 10 8 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 57543981955105 0 1 11 10 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 59890181642785 0 1 11 7 6 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e39 G with r4_9|b4_9
      · rcases e2 G with r0_4|b0_4
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 225352181025 0 1 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 113458411733025 0 1 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
            · rcases e55 G with r7_11|b7_11
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 225845870625 0 1 9 8 6 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                · rcases e1 G with r0_3|b0_3
                  · rcases e53 G with r7_9|b7_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73669298184225 0 1 10 11 5 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 113455861635105 0 1 9 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 148642649628705 0 1 9 4 5 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 88168169183265 0 1 9 7 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 224790024225 0 1 9 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                              · exact Or.inr (fast10 57206372895265 0 1 11 10 6 7 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57691695258145 0 1 11 10 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e40 G with r4_10|b4_10
                      · rcases e53 G with r7_9|b7_9
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 88186690762785 0 1 9 8 11 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 92361399171105 0 1 4 10 11 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 113820932745505 0 1 4 5 8 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 57691695261985 0 1 11 10 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 57754431891745 0 1 11 10 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 57764709705505 0 1 11 10 6 7 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
              · exact Or.inr (fast10 59890181642785 0 1 11 7 6 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57552571889185 0 1 11 10 9 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 57552569539105 0 1 11 10 9 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e50 G with r6_10|b6_10
    · rcases e48 G with r6_8|b6_8
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 129968218570785 0 1 9 8 6 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_0 G r0_7))
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 129965803241505 0 1 9 8 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
          · exact Or.inr (fast10 57520359634465 0 1 11 10 9 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 57546236795425 0 1 11 10 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 57829134203425 0 1 11 10 6 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_503 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r0_7 : G.red 0 7) (b2_9 : G.blue 2 9) (b3_8 : G.blue 3 8) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (r1_6 : G.red 1 6) (b2_8 : G.blue 2 8) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 73669702870305 0 1 10 11 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
  · rcases e35 G with r3_11|b3_11
    · exact Or.inl (fast9 73669835968545 0 1 10 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 3301091791905 0 1 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e39 G with r4_9|b4_9
        · rcases e49 G with r6_9|b6_9
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 74103621353505 0 1 10 11 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 3782127009825 0 1 10 3 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 483592127265 0 1 2 3 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                · rcases e2 G with r0_4|b0_4
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 277350807585 0 1 6 9 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 74112161021985 0 1 10 11 6 9 8 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_0 G r0_7))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 74013401874465 0 1 10 11 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 225326764065 0 1 9 8 4 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_0 G r0_3))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 3670393946145 0 1 10 6 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                                · exact Or.inr (fast10 130331940266785 0 1 2 7 6 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e3 G with r0_5|b0_5
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 296412940065 0 1 6 9 8 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 113976708071680 2 4 5 7 6 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9))
                              · exact Or.inr (fast10 129766407553825 0 1 2 3 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                            · exact Or.inr (fast10 123181109320225 0 1 4 5 7 6 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 73669786755105 0 1 10 11 6 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 111777118961920 2 7 6 3 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 3888677978145 0 1 10 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e33 G with r3_9|b3_9
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 130293257797665 0 1 6 7 5 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 3575969697825 0 1 10 9 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 144335219073280 2 3 10 9 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                                · exact Or.inr (fast10 113912280285985 0 1 2 7 6 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 88005868602145 0 1 2 3 11 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_0 G b0_8))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e6 G with r0_8|b0_8
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 590143107105 0 1 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 93011818527265 0 1 3 10 11 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                              · exact Or.inr (fast10 113293813941025 0 1 2 7 6 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 87996169165345 0 1 7 6 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148730432611105 0 1 2 9 8 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
          · rcases e15 G with r1_7|b1_7
            · rcases e54 G with r7_10|b7_10
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 132313229033505 0 1 6 4 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e31 G with r3_7|b3_7
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 74013300129825 0 1 10 11 9 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 589541363745 0 1 6 7 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 73669786632225 0 1 10 11 6 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e2 G with r0_4|b0_4
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 298775181345 0 1 4 9 8 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 363251269665 0 1 6 8 9 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167127650883105 0 1 4 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 73668630246945 0 1 10 11 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                      · rcases e13 G with r1_5|b1_5
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 290185377825 0 1 8 9 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 9897807996705 0 1 6 4 5 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 169752257381665 0 1 8 3 2 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 141100248504865 0 1 5 8 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 150635010020880 1 6 4 5 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 141100255425025 0 2 3 8 9 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 105916168548865 0 2 3 8 9 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 88476431391265 0 1 4 5 11 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e2 G with r0_4|b0_4
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 75867972268065 0 1 6 11 10 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167127702331425 0 1 6 4 5 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 444936302625 0 1 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 436346499105 0 1 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 208714098465 0 1 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e10 G with r1_2|b1_2
                                              · exact Or.inl (fast9 131943814546785 0 4 5 3 2 1 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 150634539139185 0 4 5 3 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 169768329970465 0 1 2 7 6 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                                          · rcases e28 G with r3_4|b3_4
                                            · rcases e41 G with r4_11|b4_11
                                              · rcases e22 G with r2_6|b2_6
                                                · exact Or.inl (fast9 131943895544865 0 1 3 2 6 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 111051807363105 0 1 6 7 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 53212618991905 0 1 11 5 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 53285919918625 0 1 11 4 5 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 52821810833185 0 1 11 5 4 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 186334304023585 0 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 71032185574945 0 1 5 11 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 148804319445505 0 2 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 88624372844065 0 1 4 5 11 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e11 G with r1_3|b1_3
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 132356132646945 0 1 3 5 4 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e40 G with r4_10|b4_10
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167127751667745 0 1 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 6598571799585 0 1 3 2 7 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 287922550305 0 1 8 9 4 2 3 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 148804319453440 2 3 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 113252000673825 0 1 3 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 134729707168000 2 3 7 6 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
                                  · exact Or.inr (fast10 175962214070305 0 1 4 5 6 7 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 183988691411200 2 3 7 6 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e10 G with r1_2|b1_2
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 167127751668240 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 59672564369185 0 1 11 9 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 130041308545825 0 1 2 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 88613937444385 0 1 4 5 11 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                      · exact Or.inr (fast10 167569306696225 0 1 3 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 150922550344225 0 1 8 9 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e38 G with r4_8|b4_8
                · rcases e3 G with r0_5|b0_5
                  · rcases e11 G with r1_3|b1_3
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 208714098465 0 1 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 207862662945 0 1 9 4 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 589004492865 0 7 6 1 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e20 G with r2_4|b2_4
                              · rcases e19 G with r1_11|b1_11
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 73688763762465 0 1 10 11 8 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 444932109345 0 1 3 2 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 225762965025 0 1 9 8 4 2 3 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_0 G r0_7))
                                      · rcases e13 G with r1_5|b1_5
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e40 G with r4_10|b4_10
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 129744922555425 0 1 3 2 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e28 G with r3_4|b3_4
                                                · rcases e59 G with r9_11|b9_11
                                                  · exact Or.inl (fast9 76072470611745 0 1 9 11 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · rcases e52 G with r7_8|b7_8
                                                      · exact Or.inl (fast9 517817647905 0 1 2 3 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                      · rcases e55 G with r7_11|b7_11
                                                        · exact Or.inl (fast9 148436491322145 0 1 2 3 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                        · rcases e50 G with r6_10|b6_10
                                                          · exact Or.inl (fast9 7699137184545 0 1 2 3 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                          · rcases e41 G with r4_11|b4_11
                                                            · rcases e30 G with r3_6|b3_6
                                                              · exact Or.inl (fast9 225888794145 0 1 9 8 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                              · rcases e16 G with r1_8|b1_8
                                                                · rcases e58 G with r9_10|b9_10
                                                                  · exact Or.inl (fast9 5785330812705 0 1 8 9 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                  · exact Or.inr (fast10 132604235887105 0 2 3 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 141026953042465 0 1 8 9 6 7 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 71032189039105 0 2 3 11 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 88624374760225 0 1 2 3 11 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 150677776249345 0 2 3 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 75911558214145 0 2 3 11 10 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                          · exact Or.inr (fast10 148452954223105 0 2 3 8 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 150677203482145 0 1 5 7 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 60037066147105 0 1 11 3 2 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 95221442609665 0 2 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 88624372844065 0 1 4 5 11 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 167488524401185 0 1 3 8 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 167488534884865 0 2 3 8 9 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                · exact Or.inr (fast10 113952081322240 2 3 8 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9))
            · exact Or.inr (fast10 151003332639265 0 1 7 6 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
        · rcases e48 G with r6_8|b6_8
          · rcases e11 G with r1_3|b1_3
            · rcases e50 G with r6_10|b6_10
              · rcases e13 G with r1_5|b1_5
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 74039180132385 0 1 10 11 9 8 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 94783872172065 0 1 9 8 11 10 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 148436590866465 0 1 3 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 225845993505 0 1 9 8 6 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 99545587851520 2 3 6 7 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10))
                · exact Or.inr (fast10 151002463631905 0 1 5 4 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e23 G with r2_7|b2_7
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 654752044560 1 6 4 5 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 130443618361600 2 3 8 7 6 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9))
                · exact Or.inr (fast10 132232000119040 2 3 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 150993878006305 0 1 3 8 9 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
          · rcases e15 G with r1_7|b1_7
            · rcases e23 G with r2_7|b2_7
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 150635010020880 1 6 4 5 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e46 G with r5_10|b5_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 3300552955425 0 1 10 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 3300519155745 0 1 10 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 141035830911745 0 3 2 9 8 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 113951195603200 2 3 8 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_2 G b2_9))
              · rcases e34 G with r3_10|b3_10
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57177161551905 0 1 11 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 53221494426145 0 1 11 5 4 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 74185516130560 2 3 10 11 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 158764347361825 0 1 7 6 8 9 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_504 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r0_7 : G.red 0 7) (b2_9 : G.blue 2 9) (b3_8 : G.blue 3 8) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (r1_6 : G.red 1 6) (b2_8 : G.blue 2 8) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e28 G with r3_4|b3_4
    · rcases e42 G with r5_6|b5_6
      · rcases e57 G with r8_11|b8_11
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 88186684995105 0 1 9 8 11 2 3 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_7 (r7_0 G r0_7))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 130395240875280 1 6 4 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 94783754760225 0 1 9 8 11 10 3 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_4 r4_7 (r7_0 G r0_7))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 88186819141665 0 1 9 8 11 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e2 G with r0_4|b0_4
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 111630550106145 0 1 6 5 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 132313229033505 0 1 6 4 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 225896128545 0 1 9 8 4 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 88186792968225 0 1 9 8 11 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 109578666123520 2 3 10 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 144396810614305 0 1 10 8 9 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
        · rcases e26 G with r2_10|b2_10
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 76074877220385 0 1 9 11 10 2 3 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_7 (r7_0 G r0_7))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167125823285025 0 1 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 148436536284705 0 1 6 4 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e30 G with r3_6|b3_6
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57177155265825 0 1 11 10 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 4400520652065 0 1 6 10 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 109368456550945 0 1 10 6 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 179583722747425 0 1 10 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
          · rcases e1 G with r0_3|b0_3
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 443514458145 0 1 6 7 4 9 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_0 G r0_3))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 434924654625 0 1 6 7 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                · rcases e51 G with r6_11|b6_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 76278678392865 0 1 6 11 10 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 70371218318625 0 1 6 11 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 75868776456225 0 1 6 11 10 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 225896128545 0 1 9 8 4 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 208714098465 0 1 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 73699647949345 0 1 10 11 5 4 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 208716195105 0 1 9 4 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 73699047311905 0 1 10 11 6 7 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 225896128545 0 1 9 8 4 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 74247105325345 0 1 10 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
      · rcases e52 G with r7_8|b7_8
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 434924654625 0 1 6 7 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
          · rcases e55 G with r7_11|b7_11
            · rcases e49 G with r6_9|b6_9
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 148436536284705 0 1 6 4 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 517913002785 0 1 2 3 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 140739960137505 0 1 6 4 5 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 148436541530145 0 1 6 4 5 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 277350807585 0 1 6 9 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 129783230103585 0 1 6 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 517912872225 0 1 4 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 589542285345 0 1 6 7 4 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 3661583395105 0 1 10 8 9 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 590109452065 0 1 4 5 6 7 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                            · exact Or.inr (fast10 73712213727265 0 1 10 11 5 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 74247105325345 0 1 10 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 74182781085985 0 1 10 11 5 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 225894162465 0 1 9 8 5 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 73703089023265 0 1 10 11 7 6 5 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 73703623793185 0 1 10 11 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 74320119757345 0 1 10 11 5 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
  · exact Or.inr (fast10 74182680812065 0 1 10 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_505 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r0_7 : G.red 0 7) (b2_9 : G.blue 2 9) (b3_8 : G.blue 3 8) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e54 G with r7_10|b7_10
    · rcases e12 G with r1_4|b1_4
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 225762108705 0 1 9 8 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
        · rcases e55 G with r7_11|b7_11
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 148436490081825 0 1 4 5 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
            · rcases e2 G with r0_4|b0_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 94783226314785 0 1 9 8 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 131943815665185 0 1 4 5 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e48 G with r6_8|b6_8
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 132377670254625 0 1 4 6 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 225845870625 0 1 9 8 6 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 151141023242785 0 1 6 7 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 113251116613665 0 1 4 6 7 11 10 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_0 G r0_5))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 225327808545 0 1 9 8 4 6 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
                              · exact Or.inr (fast10 130396331203105 0 1 6 7 3 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · exact Or.inr (fast10 131958632192545 0 1 6 8 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 150993928325665 0 1 6 8 9 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 224689485345 0 1 9 8 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 167148376844065 0 1 6 7 8 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                      · exact Or.inr (fast10 167156966778145 0 1 6 7 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
              · rcases e48 G with r6_8|b6_8
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 225845870625 0 1 9 8 6 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 148435203937825 0 1 6 7 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 148451310065185 0 1 6 8 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
          · rcases e38 G with r4_8|b4_8
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 225326764065 0 1 9 8 4 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_0 G r0_3))
              · exact Or.inr (fast10 95138944690465 0 1 6 7 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 87996420823585 0 1 6 7 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e58 G with r9_10|b9_10
        · rcases e23 G with r2_7|b2_7
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 4605656666145 0 1 9 10 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
            · exact Or.inr (fast10 95137825007905 0 1 4 5 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 75894659119120 1 4 5 11 10 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 95073400494625 0 1 4 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e38 G with r4_8|b4_8
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 225762965025 0 1 9 8 4 2 3 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_0 G r0_7))
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 225326764065 0 1 9 8 4 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_0 G r0_3))
          · exact Or.inr (fast10 111051806386465 0 1 6 7 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
      · rcases e59 G with r9_11|b9_11
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 76074986176545 0 1 9 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
          · exact Or.inr (fast10 92393393592865 0 1 6 10 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111567194593825 0 1 6 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 113285186755105 0 1 6 7 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_506 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r0_7 : G.red 0 7) (b2_9 : G.blue 2 9) (b3_8 : G.blue 3 8) (b5_11 : G.blue 5 11) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e18 G with r1_10|b1_10
    · rcases e30 G with r3_6|b3_6
      · rcases e49 G with r6_9|b6_9
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 150633685739280 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 653427762960 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e12 G with r1_4|b1_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 151075561816080 1 4 5 3 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e14 G with r1_6|b1_6
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 3301091791905 0 1 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 208648108065 0 1 9 6 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 73669835968545 0 1 10 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 653427884145 0 7 6 3 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 619069265025 0 7 6 2 3 5 4 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 92374166866465 0 1 8 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e3 G with r0_5|b0_5
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 74010986579745 0 1 10 11 9 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 73667436705825 0 1 10 11 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                                      · rcases e13 G with r1_5|b1_5
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 36897510945 0 1 4 5 3 2 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 444933878865 0 5 3 2 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 88688933946145 0 1 2 3 11 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 141464683443745 0 1 5 4 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 71096612565505 0 2 3 11 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 132668320867585 0 5 4 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 132668375499265 0 2 6 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 111070445842945 0 2 3 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 123180792781345 0 1 6 7 4 5 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · rcases e58 G with r9_10|b9_10
                · rcases e51 G with r6_11|b6_11
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 92565244710945 0 1 9 10 11 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                    · exact Or.inr (fast10 95137825007905 0 1 4 5 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 113285215263265 0 1 4 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 95073400494625 0 1 4 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 93061361639680 2 3 8 10 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_2 G b2_9))
      · exact Or.inr (fast10 132668375507200 2 3 6 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
    · rcases e49 G with r6_9|b6_9
      · rcases e52 G with r7_8|b7_8
        · rcases e30 G with r3_6|b3_6
          · rcases e4 G with r0_6|b0_6
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 361741320225 0 1 7 8 9 4 5 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_0 G r0_6))
              · exact Or.inr (fast10 74182680812065 0 1 10 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111070445842945 0 2 3 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 73669298002465 0 1 10 11 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 73703523523105 0 1 10 11 5 4 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 74287773256225 0 1 10 11 5 4 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_0 G b0_2))
  · exact Or.inr (fast10 113284868250145 0 1 7 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_507 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (r5_9 : G.red 5 9) (_b0_10 : G.blue 0 10) (b2_10 : G.blue 2 10) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e57 G with r8_11|b8_11
  · rcases e20 G with r2_4|b2_4
    · exact Or.inl (fast9 105851486019840 2 3 5 9 8 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 88186006044705 0 1 9 8 11 7 6 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_0 G r0_5))
      · rcases e31 G with r3_7|b3_7
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 123799835254800 1 3 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 123799835255040 2 3 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
            · rcases e38 G with r4_8|b4_8
              · rcases e42 G with r5_6|b5_6
                · rcases e51 G with r6_11|b6_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 95211961651200 3 5 6 7 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_3 G r3_9))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 123798242538000 1 2 3 5 4 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 74321496576000 3 6 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 158628295614720 2 3 5 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 233946058785 0 1 9 5 4 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 516275392545 0 1 7 6 3 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · rcases e13 G with r1_5|b1_5
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 93013793583120 1 5 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 132587052007440 1 5 4 6 7 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 123799833949200 1 5 3 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                            · rcases e44 G with r5_8|b5_8
                                              · rcases e19 G with r1_11|b1_11
                                                · exact Or.inl (fast9 158846482079760 1 5 4 6 7 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                                                · exact Or.inr (fast10 131944232997985 0 5 4 2 3 1 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 9305740018465 0 1 2 4 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 9241313412385 0 1 5 4 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 6005247772705 0 1 7 6 10 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 9094184895265 0 1 2 9 8 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 8068642911265 0 1 3 2 9 8 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 148806272300065 0 1 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 3662156334625 0 1 10 8 9 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 186178244671105 0 5 4 8 9 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e14 G with r1_6|b1_6
          · rcases e38 G with r4_8|b4_8
            · rcases e53 G with r7_9|b7_9
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 123798175307280 1 6 4 5 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 130395245195280 1 6 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 130395245072400 1 6 4 5 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 123799835255040 2 3 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 123516971139105 0 1 5 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 4834424227585 0 5 4 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 6007052081185 0 1 5 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 179583152326945 0 1 10 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 3660933855265 0 1 10 8 9 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 123799835255040 2 3 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
              · rcases e46 G with r5_10|b5_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 123799835254800 1 3 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 186178244671105 0 5 4 8 9 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 3808029939745 0 1 10 5 4 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
          · exact Or.inr (fast10 185819195462785 0 5 4 2 3 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e11 G with r1_3|b1_3
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 95177608208400 1 3 6 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_1 G r1_9))
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 132561568538640 1 3 5 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
        · rcases e35 G with r3_11|b3_11
          · rcases e32 G with r3_8|b3_8
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 158619707777040 1 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
              · rcases e42 G with r5_6|b5_6
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 88168825700385 0 1 9 3 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 53430558531600 1 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e14 G with r1_6|b1_6
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 94559232598800 1 3 2 7 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_1 G r1_6))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 290066933520 1 3 8 9 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_1 G r1_6))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 208142702625 0 1 9 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 59734413060385 0 1 11 8 9 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 130105987956865 0 4 5 8 9 10 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11) b1_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 74287206047760 1 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 106207363887120 1 4 5 6 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 8133061871905 0 1 4 5 8 9 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_0 G b0_7))
                        · exact Or.inr (fast10 3815383893025 0 1 10 2 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 59737249349665 0 1 11 8 9 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e42 G with r5_6|b5_6
              · rcases e13 G with r1_5|b1_5
                · rcases e21 G with r2_5|b2_5
                  · rcases e49 G with r6_9|b6_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 588533609505 0 1 3 2 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 70851232346145 0 1 3 11 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 53430557548560 1 3 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 111671167165200 1 3 2 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 88615495418640 1 5 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 106173608121360 1 4 5 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                                · exact Or.inr (fast10 5534757647905 0 1 4 5 10 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e20 G with r2_4|b2_4
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 588518863905 0 1 3 2 4 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 436349444880 1 3 2 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_1 G r1_7))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 363334148880 1 3 2 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 105555135378465 0 1 3 2 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 131943099540240 1 3 2 4 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                                    · exact Or.inr (fast10 4980705748225 0 4 5 10 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 109434312589345 0 1 10 4 5 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 3881191105825 0 1 10 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186187704727585 0 1 7 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e37 G with r4_7|b4_7
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 589827551265 0 1 3 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 371636908065 0 1 3 5 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 57794783289360 1 3 11 10 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_1 G r1_9))
                            · exact Or.inr (fast10 9305737810945 0 4 5 2 3 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 3597580986145 0 1 10 9 8 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 3335735506465 0 1 10 4 5 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · rcases e23 G with r2_7|b2_7
                  · rcases e39 G with r4_9|b4_9
                    · rcases e48 G with r6_8|b6_8
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 95177556894480 1 3 2 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_1 G r1_9))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 654032839440 1 3 2 7 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 53284531872000 2 3 11 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                            · exact Or.inr (fast10 3597580986145 0 1 10 9 8 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 5534756664865 0 1 5 4 10 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 186186835720225 0 1 5 4 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 5942627567905 0 1 5 4 10 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 6960691229185 0 2 3 8 9 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e38 G with r4_8|b4_8
            · rcases e22 G with r2_6|b2_6
              · rcases e13 G with r1_5|b1_5
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 113869590635280 1 3 2 6 7 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_1 G r1_9))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 645663236880 1 3 2 6 7 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_1 G r1_9))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 654251074320 1 3 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 433946130465 0 1 5 4 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 158692718895120 1 5 4 8 9 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                          · exact Or.inr (fast10 59376220456225 0 1 11 3 2 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 146677431573025 0 1 5 4 10 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 109150839273505 0 1 10 9 8 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e13 G with r1_5|b1_5
              · rcases e23 G with r2_7|b2_7
                · rcases e48 G with r6_8|b6_8
                  · rcases e21 G with r2_5|b2_5
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 442521695265 0 1 3 2 5 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 654031856400 1 3 2 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 76311378276865 0 2 3 11 10 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 179516755843105 0 1 10 9 8 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 654000399120 1 3 2 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 75903505150465 0 2 3 11 10 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · rcases e42 G with r5_6|b5_6
                  · rcases e49 G with r6_9|b6_9
                    · rcases e3 G with r0_5|b0_5
                      · rcases e48 G with r6_8|b6_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 87962668250145 0 1 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 92360714760225 0 1 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 141035830259745 0 1 3 9 8 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                              · exact Or.inr (fast10 144332383754785 0 1 10 9 8 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 179518727821345 0 1 10 9 8 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 130105836013825 0 5 4 8 9 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 109434307105825 0 1 10 2 3 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 179222380582945 0 1 10 4 5 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 184052236982305 0 1 5 4 8 9 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
    · rcases e49 G with r6_9|b6_9
      · rcases e25 G with r2_9|b2_9
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 111671166378240 2 3 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
          · rcases e48 G with r6_8|b6_8
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 93013542969600 2 3 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
              · rcases e20 G with r2_4|b2_4
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 74287206048000 2 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 132561568538880 2 3 5 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 208178598945 0 1 9 2 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 123370344096000 2 3 9 8 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                          · exact Or.inr (fast10 146677438231585 0 1 3 2 10 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e14 G with r1_6|b1_6
                          · rcases e24 G with r2_8|b2_8
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 579880764705 0 1 6 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 70988064978960 1 6 7 11 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_1 G r1_9))
                                · exact Or.inr (fast10 146677439214625 0 1 3 2 10 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 8133067420705 0 1 3 2 8 9 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 184207982067745 0 1 6 7 5 4 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 5942634099745 0 1 3 2 10 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
                · rcases e52 G with r7_8|b7_8
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 106207917646080 2 3 5 4 6 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9))
                    · exact Or.inr (fast10 148436911731745 0 1 3 2 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 148475415442465 0 1 3 2 4 5 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_0 G b0_7))
            · rcases e20 G with r2_4|b2_4
              · rcases e44 G with r5_8|b5_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 105915910529280 2 3 5 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                  · exact Or.inr (fast10 111568905843745 0 1 3 2 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 5534760973345 0 1 3 2 10 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 129779567506465 0 1 3 2 4 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
        · rcases e38 G with r4_8|b4_8
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 74321559490560 3 5 10 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9))
            · rcases e41 G with r4_11|b4_11
              · rcases e14 G with r1_6|b1_6
                · rcases e43 G with r5_7|b5_7
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 580950331425 0 1 6 7 5 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 106173609357840 1 2 3 5 4 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 106172434974480 1 6 7 5 4 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_1 G r1_9))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 74321496571920 1 6 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 132313597883425 0 1 3 2 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 132313456325665 0 1 3 2 9 8 11 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 186333448394305 0 7 6 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 183987818017825 0 1 3 2 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
          · rcases e42 G with r5_6|b5_6
            · rcases e46 G with r5_10|b5_10
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 132149257715745 0 1 9 3 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                · exact Or.inr (fast10 186178244671105 0 5 4 8 9 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186186841142305 0 1 3 2 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 372211397665 0 1 3 2 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 111633330353185 0 1 3 2 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))

theorem b910_508 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (r5_9 : G.red 5 9) (b0_10 : G.blue 0 10) (b2_10 : G.blue 2 10) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 158628295614720 2 3 5 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
    · rcases e59 G with r9_11|b9_11
      · rcases e13 G with r1_5|b1_5
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 113869584564240 1 5 4 6 7 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_1 G r1_9))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 74321559486480 1 5 10 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e16 G with r1_8|b1_8
              · rcases e37 G with r4_7|b4_7
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 371669286945 0 1 5 3 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 654532097040 1 5 3 2 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 141357947892240 1 2 3 5 4 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_1 G r1_9))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 654280438800 1 5 3 2 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 289782976545 0 1 8 9 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 132217971474465 0 1 5 9 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 132310766272545 0 1 5 3 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 111633330357025 0 1 2 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 185819167474465 0 1 2 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 106142938394640 1 5 4 6 7 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_1 G r1_8))
                              · exact Or.inr (fast10 131942563078945 0 1 2 7 6 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 645656708880 1 5 4 6 7 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_1 G r1_9))
                            · exact Or.inr (fast10 3741088847905 0 1 10 5 4 9 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 6088659780385 0 1 2 3 10 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 179222127937825 0 1 10 5 4 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
              · rcases e53 G with r7_9|b7_9
                · rcases e20 G with r2_4|b2_4
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 106069925372160 2 3 5 6 7 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e25 G with r2_9|b2_9
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 483338372385 0 1 5 3 2 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 132561568538880 2 3 5 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                            · exact Or.inr (fast10 111341272598305 0 1 8 9 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 186105353757985 0 1 8 9 2 3 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 11283003181345 0 1 8 9 4 5 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 4413772433185 0 1 8 10 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 186106670774305 0 1 8 9 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e40 G with r4_10|b4_10
          · rcases e20 G with r2_4|b2_4
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 105915910529280 2 3 5 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
              · exact Or.inr (fast10 111070692804385 0 1 5 8 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 185818060047745 0 7 6 3 2 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 111053513197345 0 1 5 4 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 109215263786785 0 1 10 8 9 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e57 G with r8_11|b8_11
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 88186006544640 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
      · exact Or.inr (fast10 3318556755745 0 1 10 8 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e43 G with r5_7|b5_7
      · rcases e21 G with r2_5|b2_5
        · rcases e12 G with r1_4|b1_4
          · rcases e3 G with r0_5|b0_5
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 413735811105 0 1 4 6 7 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
              · exact Or.inr (fast10 179810785580065 0 1 10 2 3 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 94578017535745 0 5 4 8 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 94578015438625 0 1 4 8 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 3318556755745 0 1 10 8 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 3317734677025 0 1 10 8 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_509 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e30 G with r3_6|b3_6
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 123799835131920 1 4 5 3 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
      · rcases e20 G with r2_4|b2_4
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150635072934945 0 1 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e42 G with r5_6|b5_6
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 132561565270800 1 4 2 3 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 654820131600 1 4 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e35 G with r3_11|b3_11
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 88614889482000 1 4 6 7 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 76485616895760 1 6 7 11 10 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_1 G r1_9))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e31 G with r3_7|b3_7
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 590105244705 0 1 4 2 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 654285357840 1 4 2 3 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 129744675947280 1 4 2 3 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 105555139187745 0 1 4 2 3 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 131943160235280 1 4 5 3 2 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 88615493452560 1 4 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 3743472159265 0 1 10 4 5 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 106207363887120 1 4 5 6 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 9159712387585 0 2 3 8 9 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 3325721877025 0 1 10 6 7 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 3743606413345 0 1 10 4 5 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 3743757371425 0 1 10 4 5 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 88168825700385 0 1 9 3 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 113822062477345 0 1 6 7 8 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 76485616895760 1 6 7 11 10 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_1 G r1_9))
                      · exact Or.inr (fast10 148868985559585 0 1 6 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 144478410414625 0 1 10 4 5 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · rcases e23 G with r2_7|b2_7
              · rcases e34 G with r3_10|b3_10
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 654532822800 1 4 5 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 129744670774305 0 1 4 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 111705388630800 1 4 2 3 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e40 G with r4_10|b4_10
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 93013539958800 1 4 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 113251116613665 0 1 4 6 7 11 10 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_0 G r0_5))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 132149164983585 0 1 9 3 2 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 76485616895760 1 6 7 11 10 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_1 G r1_9))
                                    · exact Or.inr (fast10 186115549167745 0 4 5 9 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 95211959250960 1 4 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 3334879877665 0 1 10 4 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 3318558975265 0 1 10 8 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 111671163110160 1 4 2 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                      · exact Or.inr (fast10 74255813642785 0 1 10 11 4 5 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 92868626625025 0 2 3 10 11 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 74103628237345 0 1 10 11 8 9 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
        · rcases e34 G with r3_10|b3_10
          · rcases e22 G with r2_6|b2_6
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 113869585547280 1 4 5 6 7 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_1 G r1_9))
              · rcases e53 G with r7_9|b7_9
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 95211959250960 1 4 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 3318558971425 0 1 10 8 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 3661049170465 0 1 10 8 9 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 3662154237985 0 1 10 8 9 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 179808813597985 0 1 10 3 2 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
    · rcases e21 G with r2_5|b2_5
      · rcases e43 G with r5_7|b5_7
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 88186006544640 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
          · rcases e28 G with r3_4|b3_4
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150634978559265 0 1 4 3 2 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e20 G with r2_4|b2_4
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 654568473360 1 4 2 3 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 208464659745 0 1 9 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 208178595105 0 1 9 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 95177552332560 1 4 5 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_1 G r1_9))
                          · exact Or.inr (fast10 3878466245665 0 1 10 2 3 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 3741056277025 0 1 10 4 5 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 11584121750785 0 7 6 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 3662154268705 0 1 10 8 9 5 4 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 3661331733025 0 1 10 8 9 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 3662153811745 0 1 10 8 9 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e48 G with r6_8|b6_8
    · rcases e35 G with r3_11|b3_11
      · rcases e22 G with r2_6|b2_6
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150841231164705 0 1 9 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e32 G with r3_8|b3_8
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 88168826683425 0 1 9 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 105778468442145 0 1 9 8 3 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e27 G with r2_11|b2_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 167632660865280 2 3 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 158546693341440 2 8 9 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 95212028497920 3 5 4 7 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_3 G r3_9))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 158555251810560 2 3 9 8 6 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 8286439148065 0 1 4 5 7 6 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186186836707105 0 1 4 5 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 123370335148065 0 1 9 8 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 186178249106305 0 3 2 8 9 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 372206962465 0 1 4 5 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e11 G with r1_3|b1_3
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 93013542969360 1 3 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 111705391898640 1 3 5 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 224790024225 0 1 9 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                            · exact Or.inr (fast10 148803441371425 0 1 4 5 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 95137830679585 0 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e20 G with r2_4|b2_4
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 111340451078400 2 3 8 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 223496067105 0 1 9 8 3 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 186179087958145 0 6 7 8 9 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 74258381669665 0 1 10 11 2 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 371384883745 0 1 4 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 186178249110145 0 2 3 8 9 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e37 G with r4_7|b4_7
          · rcases e20 G with r2_4|b2_4
            · rcases e32 G with r3_8|b3_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150841130894625 0 1 9 3 2 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 150858394640640 2 3 9 8 6 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                  · exact Or.inr (fast10 8068788324385 0 1 4 5 9 8 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 372206958625 0 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 3662154237985 0 1 10 8 9 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 3661617367585 0 1 10 8 9 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
      · exact Or.inr (fast10 148803441367585 0 1 4 5 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 186178836299905 0 7 6 8 9 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_510 (_b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r7_8 : G.red 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 444684521505 0 1 4 5 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
  · rcases e10 G with r1_2|b1_2
    · exact Or.inl (fast9 654819275280 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
    · rcases e20 G with r2_4|b2_4
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 508225093665 0 1 4 6 7 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
        · rcases e35 G with r3_11|b3_11
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 95212714214160 1 4 2 3 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e30 G with r3_6|b3_6
              · rcases e39 G with r4_9|b4_9
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150857874173985 0 1 9 8 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 247078470945 0 1 9 3 2 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158837890056225 0 1 4 6 7 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 151068008935440 1 4 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 57756120326400 2 3 11 10 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 167487391272960 3 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 151141308637440 2 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 371384881185 0 1 4 5 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 158911189631760 1 4 2 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 74322093953040 1 4 10 11 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 654818038800 1 4 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 59374794418465 0 1 11 7 6 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 183620998611745 0 1 2 3 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 654820131600 1 4 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 74322093953040 1 4 10 11 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 144699433418785 0 1 10 4 5 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 9940825883425 0 1 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 654818034960 1 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 113903952462625 0 1 2 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 654818038800 1 4 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 9241062867745 0 1 2 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · rcases e44 G with r5_8|b5_8
                · rcases e40 G with r4_10|b4_10
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 167350551121920 3 5 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11))
                    · exact Or.inr (fast10 8351121425185 0 1 2 3 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 131943100924705 0 1 2 3 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 131981755040545 0 1 2 3 6 7 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 654820131600 1 4 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e39 G with r4_9|b4_9
              · rcases e40 G with r4_10|b4_10
                · rcases e44 G with r5_8|b5_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 74320121586960 1 4 10 11 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 572963131425 0 1 4 5 8 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 131960021786880 2 3 5 8 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 453236708385 0 1 4 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 9158853730560 2 3 5 8 9 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_2 G r2_4))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 149066587971840 2 3 8 7 6 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                    · exact Or.inr (fast10 129766155895585 0 1 2 3 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 97201988584225 0 1 2 3 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 130041033786145 0 1 2 9 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                    · exact Or.inr (fast10 95137982071585 0 1 2 3 11 10 8 9 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_0 G b0_5))
                  · exact Or.inr (fast10 94590908515105 0 1 2 3 11 10 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 94560844202785 0 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 95137831666465 0 1 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · rcases e45 G with r5_9|b5_9
        · rcases e44 G with r5_8|b5_8
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 508224049185 0 1 4 6 7 8 9 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_0 G r0_3))
            · rcases e47 G with r5_11|b5_11
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150660279631905 0 1 4 6 7 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e49 G with r6_9|b6_9
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 150866437873920 2 3 9 6 7 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158837898412065 0 1 4 6 7 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 151068016246800 1 4 6 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 434925373200 1 4 6 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_1 G r1_5))
                            · exact Or.inr (fast10 148436658955105 0 3 2 4 5 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 508225093665 0 1 4 6 7 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                            · exact Or.inr (fast10 148806022923265 0 5 4 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 167277256642560 3 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11))
                      · exact Or.inr (fast10 7179731206945 0 1 2 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 99546185089825 0 1 2 3 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · rcases e49 G with r6_9|b6_9
                · rcases e7 G with r0_9|b0_9
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 620492969505 0 1 4 5 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 632525586465 0 1 8 7 6 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 92374452078625 0 1 8 10 11 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 654818034960 1 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 132667838628865 0 7 6 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 113902705967905 0 1 2 4 5 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
          · exact Or.inr (fast10 148462428750625 0 1 2 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 167570838913825 0 1 2 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))

theorem b910_511 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 345900279585 0 1 4 5 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (fast9 589820032545 0 1 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
    · rcases e13 G with r1_5|b1_5
      · rcases e54 G with r7_10|b7_10
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167127650883105 0 1 4 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 111631628632080 1 4 6 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 167402527675920 1 4 5 9 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10241353934625 0 1 4 5 9 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                · rcases e11 G with r1_3|b1_3
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 111532793471760 1 3 2 7 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 75868040340240 1 3 2 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 580988052240 1 3 2 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 551174764065 0 1 4 6 7 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 654532945680 1 3 5 4 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 111670232294160 1 3 2 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_1 G r1_9))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 654247622160 1 4 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 5017973498640 1 3 2 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                                            · exact Or.inr (fast10 148453835625985 0 5 4 8 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 57794531631120 1 3 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                                        · exact Or.inr (fast10 70885594182145 0 2 3 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 141246880498945 0 5 4 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 52812908680225 0 1 11 2 3 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 551174764065 0 1 4 6 7 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 7079524377360 1 3 2 6 7 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                                  · exact Or.inr (fast10 64069755246625 0 1 11 9 8 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 59889035072545 0 1 11 2 3 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 580954252560 1 4 6 7 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 111670232294160 1 3 2 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_1 G r1_9))
                          · exact Or.inr (fast10 52812903127585 0 1 11 4 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e25 G with r2_9|b2_9
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 111051808081680 1 4 6 7 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_1 G r1_5))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 653966599440 1 4 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 76486390548240 1 5 4 11 10 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_1 G r1_9))
                            · exact Or.inr (fast10 87997881398305 0 1 3 2 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 148806020641825 0 1 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 95075979768385 0 2 3 1 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 653966599440 1 4 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
          · rcases e35 G with r3_11|b3_11
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 132560994854160 1 4 6 7 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
              · rcases e28 G with r3_4|b3_4
                · rcases e20 G with r2_4|b2_4
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150634502518305 0 1 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 581273007120 1 4 3 2 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 158468811294480 1 9 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_1 G r1_11))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 580954252560 1 4 6 7 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 276894930465 0 1 5 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 131942529000720 1 4 6 7 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                              · exact Or.inr (fast10 62080625016865 0 1 11 7 6 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 148870449529345 0 2 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 9305488372225 0 2 3 4 5 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · rcases e40 G with r4_10|b4_10
              · rcases e10 G with r1_2|b1_2
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 130395211641360 1 2 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 95177356542480 1 2 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_1 G r1_9))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 276894930465 0 1 5 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 5018218628880 1 5 4 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_1 G r1_9))
                        · exact Or.inr (fast10 75902651871745 0 2 3 11 10 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 276894930465 0 1 5 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · exact Or.inr (fast10 94594248885025 0 1 2 3 11 10 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 75903253492225 0 2 3 11 10 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
      · rcases e40 G with r4_10|b4_10
        · rcases e35 G with r3_11|b3_11
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 123799261570320 1 4 6 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
            · rcases e39 G with r4_9|b4_9
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150634502518305 0 1 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e25 G with r2_9|b2_9
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167331932623905 0 1 9 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 95177071345920 2 7 6 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 653966599440 1 4 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 111069870725665 0 1 5 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 57589479317760 2 3 11 10 4 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7))
                    · exact Or.inr (fast10 113903945124385 0 1 5 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 148806024036385 0 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · rcases e39 G with r4_9|b4_9
            · rcases e42 G with r5_6|b5_6
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 74287449016080 1 4 10 11 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_1 G r1_9))
                · rcases e38 G with r4_8|b4_8
                  · rcases e25 G with r2_9|b2_9
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 551454742305 0 1 4 5 6 7 2 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130395277697280 2 3 5 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 167495726465280 2 7 6 5 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 551174764065 0 1 4 6 7 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167331932623905 0 1 9 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 111328109994240 2 3 4 9 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 r9_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 76281176858880 2 3 4 11 10 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 654247622160 1 4 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 87997877089825 0 1 5 4 11 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 290066687760 1 4 8 9 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6))
                                      · exact Or.inr (fast10 148868985563425 0 1 6 7 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 123190805554465 0 1 5 4 2 3 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 123190805550625 0 1 5 4 3 2 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 10034494321680 1 9 3 2 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_1 G r1_10))
                      · exact Or.inr (fast10 144399635871265 0 1 10 8 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 140760694692385 0 1 5 4 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 148461252024865 0 1 5 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 141108738038305 0 1 5 4 9 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e59 G with r9_11|b9_11
          · rcases e35 G with r3_11|b3_11
            · rcases e32 G with r3_8|b3_8
              · rcases e49 G with r6_9|b6_9
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 151139903557665 0 1 4 5 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 149054158947600 1 4 5 3 2 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 151114722074880 2 7 6 4 5 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 123734305562880 2 7 6 4 5 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 141357694993680 1 4 5 3 2 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_1 G r1_9))
                            · exact Or.inr (fast10 111091597445665 0 1 5 4 10 11 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 94594946828065 0 1 5 4 11 10 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 111714116042785 0 1 5 4 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 111086916639265 0 1 5 4 10 11 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e24 G with r2_8|b2_8
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 654532822800 1 4 5 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_1 G r1_9))
                · exact Or.inr (fast10 5525344655905 0 1 5 4 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111092016904225 0 1 5 4 10 11 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_0 G b0_7))
          · exact Or.inr (fast10 146744439734305 0 1 5 4 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_512 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 111670273935120 1 4 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_1 G r1_9))
  · rcases e13 G with r1_5|b1_5
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 111631628632080 1 4 6 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167333910085665 0 1 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e11 G with r1_3|b1_3
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 5017973498640 1 3 2 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 149054242955280 1 3 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
              · rcases e30 G with r3_6|b3_6
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 167333910093840 1 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10172753129505 0 1 3 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e49 G with r6_9|b6_9
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 95178491961360 1 3 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 3952535281680 1 3 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 9141674545185 0 1 4 5 9 6 7 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 3806507638800 1 3 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                                · exact Or.inr (fast10 52804598409505 0 1 11 4 5 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 7251316404240 1 5 4 6 7 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 64215213705505 0 1 11 7 6 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e3 G with r0_5|b0_5
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 579914314785 0 1 3 2 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 9004240618785 0 1 9 3 2 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                              · exact Or.inr (fast10 61869011671585 0 1 11 9 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 581239710480 1 3 2 6 7 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                              · exact Or.inr (fast10 92803516936705 0 2 3 10 11 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 57210854528545 0 1 11 10 3 2 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 64069755246625 0 1 11 9 8 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 167333910093840 1 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 59672816027425 0 1 11 9 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e49 G with r6_9|b6_9
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 7217561617680 1 4 5 3 2 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 148723536625680 1 4 8 9 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10310186652705 0 1 4 2 3 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 94560022840080 1 4 2 3 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57657092800545 0 1 11 10 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 94834894897185 0 1 5 9 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 433862572065 0 1 5 6 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                                  · exact Or.inr (fast10 169906054116385 0 1 3 2 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 148461191836705 0 1 3 2 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 148710645899520 2 3 5 9 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                            · exact Or.inr (fast10 169326241395745 0 1 3 2 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 176430018737185 0 1 3 2 7 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 131982741025825 0 1 3 2 4 5 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_0 G b0_7))
                · rcases e47 G with r5_11|b5_11
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 95178492936225 0 1 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 57794524907280 1 5 11 10 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_1 G r1_9))
                        · exact Or.inr (fast10 132668939318305 0 1 3 2 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 727300191265 0 1 3 2 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 111092021343265 0 1 3 2 10 11 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_0 G b0_7))
            · exact Or.inr (fast10 186334304023585 0 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e30 G with r3_6|b3_6
      · rcases e39 G with r4_9|b4_9
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167127751544865 0 1 4 5 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e38 G with r4_8|b4_8
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 10241471373345 0 1 4 5 9 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 167402628337680 1 4 5 9 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e20 G with r2_4|b2_4
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 149054239687440 1 4 2 3 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130396616536080 1 4 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 113475336867840 3 5 9 8 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 6152121369360 1 4 2 3 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 97199408323105 0 1 5 4 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 88405865400865 0 1 5 4 11 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 176576577951265 0 1 5 4 3 2 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 149054242832400 1 4 5 3 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                    · exact Or.inr (fast10 169906225284385 0 1 5 4 2 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e22 G with r2_6|b2_6
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 9416551318800 1 4 5 3 2 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_1 G r1_9))
                · exact Or.inr (fast10 148870549211425 0 1 5 4 8 9 10 11 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 129766685673505 0 1 5 4 8 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 148806124701985 0 1 5 4 9 8 10 11 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_0 G b0_7))
      · rcases e39 G with r4_9|b4_9
        · rcases e47 G with r5_11|b5_11
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 57828885073920 3 5 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 113526879485985 0 1 4 9 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 129764018133025 0 1 5 4 8 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 75894088571425 0 1 5 11 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 371383900705 0 1 5 4 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_513 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (_b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (_b7_10 : G.blue 7 10) (r1_6 : G.red 1 6) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 150976694806305 0 1 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e50 G with r6_10|b6_10
    · exact Or.inl (fast9 132216427533840 1 4 5 9 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
    · rcases e9 G with r0_11|b0_11
      · exact Or.inl (fast9 158742047127585 0 1 6 4 5 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 150976728360720 1 6 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e59 G with r9_11|b9_11
          · rcases e44 G with r5_8|b5_8
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 88238109914640 1 4 5 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 70738270233360 1 3 2 11 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_1 G r1_6))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 141356019509025 0 1 6 4 5 3 2 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 141098419906320 1 4 5 8 9 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_1 G r1_6))
                    · exact Or.inr (fast10 132668687660065 0 1 3 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e28 G with r3_4|b3_4
              · rcases e2 G with r0_4|b0_4
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 88235867469345 0 1 6 9 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 r9_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 132147558569505 0 1 9 5 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                    · exact Or.inr (fast10 3807896668705 0 1 10 4 5 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 88238109914640 1 4 5 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 132559908591120 1 6 4 5 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                    · exact Or.inr (fast10 7113633575425 0 2 3 7 6 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 3325721877025 0 1 10 6 7 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e32 G with r3_8|b3_8
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 88613803226640 1 6 4 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e28 G with r3_4|b3_4
                · rcases e2 G with r0_4|b0_4
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 132147558569505 0 1 9 5 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 360836589345 0 1 6 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 442521699105 0 1 2 3 5 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 130333471474465 0 1 2 5 4 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 109369888079905 0 1 10 4 5 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 144544248758305 0 1 10 6 7 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 179221814605345 0 1 10 6 7 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 179874639672865 0 1 10 6 7 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))

theorem b910_514 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (_b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (b7_10 : G.blue 7 10) (r1_6 : G.red 1 6) (b2_11 : G.blue 2 11) (r0_5 : G.red 0 5) (r2_10 : G.red 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · exact Or.inl (fast9 94558076765985 0 1 4 6 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 94781347759905 0 1 9 8 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
    · rcases e39 G with r4_9|b4_9
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167469369222945 0 1 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 76416067794465 0 1 4 11 10 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
          · rcases e49 G with r6_9|b6_9
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57655650968865 0 1 11 10 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · rcases e30 G with r3_6|b3_6
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 148434146514465 0 1 4 6 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 94832887564065 0 1 4 9 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 579897349665 0 1 4 6 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 7078166414625 0 1 6 3 2 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 579880641825 0 1 6 4 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 298627325985 0 1 4 9 8 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                              · exact Or.inr (fast10 57546666149665 0 1 11 10 9 8 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 59890433301025 0 1 11 6 7 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e53 G with r7_9|b7_9
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 6941800695585 0 1 6 7 9 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · exact Or.inr (fast10 59736418458145 0 1 11 8 9 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57610409646625 0 1 11 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · rcases e32 G with r3_8|b3_8
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 369427249185 0 1 6 4 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                · exact Or.inr (fast10 95140659331585 0 2 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · rcases e13 G with r1_5|b1_5
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57655650968865 0 1 11 10 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 57691443599905 0 1 11 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 87997273119265 0 1 5 4 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e13 G with r1_5|b1_5
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 167469402777360 1 6 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e43 G with r5_7|b5_7
            · rcases e28 G with r3_4|b3_4
              · rcases e21 G with r2_5|b2_5
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167469369222945 0 1 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 589826322465 0 1 4 6 7 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 148434129802785 0 1 6 4 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 225613074465 0 1 9 8 3 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                        · exact Or.inr (fast10 53221628676385 0 1 11 5 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 53284783524385 0 1 11 6 7 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 53284774124065 0 1 11 6 7 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57610821110305 0 1 11 10 8 9 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_0 G b0_2))
        · exact Or.inr (fast10 158701058263585 0 1 5 4 9 8 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_515 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (b7_10 : G.blue 7 10) (r1_6 : G.red 1 6) (b2_11 : G.blue 2 11) (r0_5 : G.red 0 5) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e31 G with r3_7|b3_7
    · exact Or.inl (fast9 443515686945 0 1 6 7 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
    · rcases e22 G with r2_6|b2_6
      · exact Or.inl (fast9 442441946145 0 1 6 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
      · rcases e19 G with r1_11|b1_11
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 57616996257825 0 1 11 10 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 57754518945825 0 1 11 10 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · rcases e59 G with r9_11|b9_11
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 53081510794785 0 1 11 9 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 57681420582945 0 1 11 10 4 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 53075185631265 0 1 11 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 151139903681040 1 2 3 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 74049539039265 0 1 10 11 9 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 74012614459425 0 1 10 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 6161138336545 0 1 2 3 10 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 8359449740065 0 1 2 3 7 6 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 433851762465 0 1 6 4 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e48 G with r6_8|b6_8
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 105913952858145 0 1 6 8 9 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 53210425946145 0 1 11 6 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 144037756836385 0 1 10 4 5 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 3953103473185 0 1 10 4 5 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                              · exact Or.inr (fast10 3743074108705 0 1 10 3 2 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 3808035357985 0 1 10 3 2 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e53 G with r7_9|b7_9
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 383384051745 0 1 6 7 9 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 5543061382945 0 1 5 4 10 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 6153080956705 0 1 5 4 10 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                      · exact Or.inr (fast10 10267659634465 0 1 5 4 9 8 2 3 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_0 G b0_7))
              · rcases e16 G with r1_8|b1_8
                · rcases e20 G with r2_4|b2_4
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 287906944545 0 1 8 9 3 2 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_5 G r5_6) (r5_0 G r0_5))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 57724370253345 0 1 11 10 4 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                      · exact Or.inr (fast10 184272154927360 2 3 7 6 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 507688353825 0 1 7 6 4 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e1 G with r0_3|b0_3
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 57754430902305 0 1 11 10 5 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                            · exact Or.inr (fast10 113611289201185 0 1 7 8 9 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (fast10 146742725093665 0 1 7 6 10 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 92802172652065 0 1 7 10 11 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · exact Or.inr (fast10 130333470360865 0 1 5 4 2 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 97047621432865 0 1 8 9 11 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · rcases e30 G with r3_6|b3_6
          · rcases e49 G with r6_9|b6_9
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 579897349665 0 1 4 6 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 579880764705 0 1 6 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 363051835425 0 1 4 8 9 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 362514972705 0 1 4 8 9 7 6 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_0 G r0_5))
                      · exact Or.inr (fast10 57610284370465 0 1 11 10 8 9 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57684105102625 0 1 11 10 2 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 57611198175265 0 1 11 10 8 9 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
          · rcases e49 G with r6_9|b6_9
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 433851762465 0 1 6 4 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
              · exact Or.inr (fast10 57611231725345 0 1 11 10 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 57765816984865 0 1 11 10 2 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
  · rcases e13 G with r1_5|b1_5
    · rcases e19 G with r1_11|b1_11
      · rcases e34 G with r3_10|b3_10
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 57754434688545 0 1 11 10 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 167539495890960 1 5 4 6 7 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e47 G with r5_11|b5_11
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 148794906796065 0 1 6 8 9 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 148434146518305 0 1 4 6 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 148435488694305 0 1 4 6 7 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 113868228821025 0 1 6 4 5 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 167126896899600 1 4 6 7 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127183224865 0 1 4 6 7 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 185969941968385 0 9 8 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 167538677018640 1 7 6 4 5 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 111256960253985 0 1 9 3 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 132668150793505 0 1 7 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 727551849505 0 1 3 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 57587048927265 0 1 11 10 3 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 74249940632065 0 2 10 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · rcases e16 G with r1_8|b1_8
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 167340638879760 1 8 9 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e21 G with r2_5|b2_5
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 289500844065 0 1 8 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e7 G with r0_9|b0_9
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 413735811105 0 1 4 6 7 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 76484834264865 0 1 6 11 10 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 433868470305 0 1 4 6 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 287904978465 0 1 8 9 3 2 5 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 r5_6 (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 186114765103360 2 3 7 9 8 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 92949367632385 0 2 3 10 11 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 619354359585 0 1 7 6 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 9093258844705 0 1 7 9 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 589539997200 1 4 6 7 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                    · exact Or.inr (fast10 5125598360065 0 2 3 10 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e59 G with r9_11|b9_11
                · rcases e18 G with r1_10|b1_10
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 289500844065 0 1 8 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 287890232865 0 1 8 9 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 369443964705 0 1 4 6 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 149053956620385 0 5 4 6 7 1 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167495204012145 0 5 4 6 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 185852636906785 0 1 7 3 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 5124491073025 0 7 6 10 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 76382615445760 2 3 7 11 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 289214533665 0 1 8 9 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · exact Or.inr (fast10 3325722863905 0 1 10 6 7 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 3954061034785 0 1 10 3 2 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                · exact Or.inr (fast10 132378025787905 0 2 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · rcases e42 G with r5_6|b5_6
            · rcases e21 G with r2_5|b2_5
              · rcases e43 G with r5_7|b5_7
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 167263329465360 1 9 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151114133759265 0 1 4 5 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 579880637985 0 1 6 4 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 92771303258145 0 1 4 10 11 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 590112571425 0 1 4 3 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 132310772170785 0 1 4 3 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 436066271265 0 1 4 3 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 414591436065 0 1 4 3 2 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 111531866161185 0 1 4 5 10 11 9 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_6 (r6_0 G r0_6))
                                            · exact Or.inr (fast10 148724416275745 0 1 8 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 134429875935265 0 1 8 9 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 53051563464225 0 1 11 9 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 6612795553825 0 1 8 4 5 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 111066394953505 0 1 8 4 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 131957115868705 0 1 8 4 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 97047621432865 0 1 8 9 11 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 131955896392225 0 1 8 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 167141342213665 0 1 8 4 5 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
            · exact Or.inr (fast10 8810963180065 0 1 8 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · rcases e21 G with r2_5|b2_5
        · rcases e43 G with r5_7|b5_7
          · rcases e28 G with r3_4|b3_4
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 589826322465 0 1 4 6 7 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 579880637985 0 1 6 4 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e42 G with r5_6|b5_6
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 371641761825 0 1 4 3 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 132310772170785 0 1 4 3 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167125825377825 0 1 6 4 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 436066271265 0 1 4 3 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 208178595105 0 1 9 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 413484152865 0 1 4 7 6 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                                    · exact Or.inr (fast10 57207220233505 0 1 11 10 2 3 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 57210702529825 0 1 11 10 2 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167125840000545 0 1 4 6 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 208433202465 0 1 9 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                · exact Or.inr (fast10 57757260973345 0 1 11 10 2 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 60037066150945 0 1 11 2 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 57207225190945 0 1 11 10 5 4 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57219291350305 0 1 11 10 2 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_0 G b0_8))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 433868470305 0 1 4 6 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
              · exact Or.inr (fast10 57211800216865 0 1 11 10 2 3 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
          · rcases e32 G with r3_8|b3_8
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 652890895905 0 1 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 57902072595745 0 1 11 10 2 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57207363757345 0 1 11 10 2 3 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
        · rcases e53 G with r7_9|b7_9
          · rcases e1 G with r0_3|b0_3
            · rcases e48 G with r6_8|b6_8
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 443791153185 0 1 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 276324390945 0 1 5 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 148847796129825 0 1 4 6 7 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 345329866785 0 1 4 5 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 57198922565665 0 1 11 10 8 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 57546665036065 0 1 11 10 9 8 4 5 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 57211806483745 0 1 11 10 2 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 57201725516065 0 1 11 10 7 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 57830130779425 0 1 11 10 2 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
    · rcases e31 G with r3_7|b3_7
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 551174760225 0 1 4 6 7 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
        · exact Or.inr (fast10 167562246883105 0 1 5 4 8 9 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
      · exact Or.inr (fast10 129766534715425 0 1 5 4 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))

theorem b910_516 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (b7_10 : G.blue 7 10) (r1_6 : G.red 1 6) (b2_11 : G.blue 2 11) (b0_5 : G.blue 0 5) (r4_9 : G.red 4 9) (r4_11 : G.red 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 167469369222945 0 1 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e49 G with r6_9|b6_9
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 10307977377825 0 1 6 4 5 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 167469402777360 1 6 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 111669192111120 1 6 3 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_1 G r1_9))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 57657939617040 1 4 11 10 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
              · exact Or.inr (fast10 64362064663585 0 1 11 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 57763022660880 1 4 11 10 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 111669192111120 1 6 3 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_1 G r1_9))
          · exact Or.inr (fast10 186107459299105 0 1 8 9 6 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e30 G with r3_6|b3_6
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150976747487265 0 1 6 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e6 G with r0_8|b0_8
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 76454720397345 0 1 4 11 10 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 588468602145 0 1 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 123733768814625 0 1 6 3 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 130333469266945 0 5 4 2 3 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
        · rcases e28 G with r3_4|b3_4
          · rcases e9 G with r0_11|b0_11
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 167469486661665 0 1 4 5 9 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 r6_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e38 G with r4_8|b4_8
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 167486551191585 0 1 4 8 9 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 167538091840545 0 1 4 2 3 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 167606810268705 0 1 4 2 3 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 158845076984865 0 1 4 2 3 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 167469421903905 0 1 6 3 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 158742049473825 0 1 6 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 158690502534945 0 1 6 8 9 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 132166439207425 0 2 9 8 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 158879488296225 0 1 6 3 2 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 92803516936705 0 2 3 10 11 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 158674403745825 0 1 6 7 9 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 7260761969665 0 5 4 2 3 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 158742049473825 0 1 6 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 132305010230785 0 5 4 8 9 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
            · rcases e37 G with r4_7|b4_7
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 653679421200 1 6 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e20 G with r2_4|b2_4
                  · rcases e57 G with r8_11|b8_11
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 151075480027920 1 4 2 3 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 130395291140880 1 4 2 3 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 113546204708880 1 4 5 9 8 11 10 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_1 G r1_6))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 130395241002000 1 6 3 2 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 123798188082465 0 1 6 3 2 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 158845110662160 1 6 3 2 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                                  · exact Or.inr (fast10 60101742318625 0 1 11 2 3 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 179729751622945 0 1 10 3 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e42 G with r5_6|b5_6
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 369422211105 0 1 6 5 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 208461583905 0 1 9 5 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 652890035745 0 1 6 5 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 150770656031760 1 9 3 2 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 151139954008080 1 3 6 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 436349444880 1 3 2 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_1 G r1_7))
                                        · exact Or.inr (fast10 97200277334305 0 1 7 6 11 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 132668687660065 0 1 3 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 208461583905 0 1 9 5 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 149052582028560 1 6 5 4 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 130292283421200 1 2 3 5 4 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_1 G r1_6))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 132355125223680 2 3 5 6 7 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                                          · exact Or.inr (fast10 111633078698785 0 1 2 3 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 653681517840 1 6 7 4 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 148453838955265 0 3 2 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e11 G with r1_3|b1_3
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 57827530317840 1 3 11 10 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 109369630938145 0 1 10 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 132377770734625 0 1 3 2 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 144544238709025 0 1 10 6 7 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 144479562541345 0 1 10 7 6 9 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e2 G with r0_4|b0_4
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 580950515745 0 1 6 7 5 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 298621427745 0 1 5 9 8 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 95211674169360 1 6 7 4 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 167170129557025 0 1 5 6 7 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 95211674169360 1 6 7 4 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 92386769908225 0 2 3 10 11 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e13 G with r1_5|b1_5
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 517094326305 0 1 5 3 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                · exact Or.inr (fast10 186187958482945 0 5 6 7 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185853237294625 0 1 5 6 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 111069877645825 0 2 3 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 207857621025 0 1 9 5 6 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 482167068705 0 1 6 7 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 186043074937345 0 2 9 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 73711965766945 0 1 10 11 2 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_0 G b0_8))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e50 G with r6_10|b6_10
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 148710394241280 2 3 5 9 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                              · exact Or.inr (fast10 92875994505985 0 3 2 10 11 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 129777900528385 0 3 2 7 6 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 185852989219585 0 3 2 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e58 G with r9_10|b9_10
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 113800577912865 0 1 6 7 4 11 10 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_0 G r0_3))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 132559926607905 0 1 6 3 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e51 G with r6_11|b6_11
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 132559976804880 1 2 3 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 95074278051840 3 4 7 6 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 148846542016545 0 1 4 5 3 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 148462428750625 0 1 2 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 132668689941505 0 5 4 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132668943696385 0 2 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 290068058145 0 1 8 9 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 111340327340065 0 1 8 9 10 11 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148870447432705 0 5 4 2 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 186334306305025 0 5 4 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e58 G with r9_10|b9_10
                · rcases e32 G with r3_8|b3_8
                  · rcases e25 G with r2_9|b2_9
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 132561031799040 2 3 5 7 6 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 132216429880080 1 3 2 9 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 76278772500240 1 5 4 11 10 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_1 G r1_6))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 95039086958625 0 1 6 4 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 148435516041505 0 1 5 4 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 94590223332385 0 1 3 2 11 10 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 76308837269520 1 5 4 11 10 9 8 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_6 (r6_1 G r1_6))
                      · exact Or.inr (fast10 186334206756385 0 1 5 4 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 167608501551120 1 4 5 3 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                      · exact Or.inr (fast10 186187908347905 0 5 4 7 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 57206828000545 0 1 11 10 2 3 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · rcases e11 G with r1_3|b1_3
                  · rcases e32 G with r3_8|b3_8
                    · rcases e31 G with r3_7|b3_7
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 111670030966800 1 3 7 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_1 G r1_9))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 589575893520 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                            · exact Or.inr (fast10 111340595775265 0 1 8 9 10 11 2 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 76310842508065 0 1 2 11 10 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 132603896354305 0 5 4 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 130105307902465 0 2 3 8 9 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 5942098342945 0 1 3 2 10 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · rcases e50 G with r6_10|b6_10
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 74255729782800 1 6 10 11 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_1 G r1_8))
              · exact Or.inr (fast10 111064644159265 0 1 8 7 10 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 113295199782145 0 5 4 3 2 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
    · rcases e18 G with r1_10|b1_10
      · rcases e38 G with r4_8|b4_8
        · rcases e7 G with r0_9|b0_9
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 653965873185 0 1 6 7 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 652892132385 0 1 6 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 74285763098145 0 1 10 11 4 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 74255696228385 0 1 10 11 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 150678024705025 0 5 4 2 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 151002464858640 1 2 3 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_1 G r1_10))
            · exact Or.inr (fast10 132668939322145 0 1 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 113285477773825 0 2 3 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
      · rcases e38 G with r4_8|b4_8
        · rcases e59 G with r9_11|b9_11
          · rcases e20 G with r2_4|b2_4
            · rcases e7 G with r0_9|b0_9
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 652892988705 0 1 6 4 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 73708209202465 0 1 10 11 2 3 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_0 G b0_5))
              · exact Or.inr (fast10 74395393484065 0 1 10 11 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 3317168699425 0 1 10 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 109215263786785 0 1 10 8 9 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 3334885430305 0 1 10 2 3 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))

theorem b910_517 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (_r3_9 : G.red 3 9) (_b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (b7_10 : G.blue 7 10) (r1_6 : G.red 1 6) (b2_11 : G.blue 2 11) (b0_5 : G.blue 0 5) (r4_9 : G.red 4 9) (b4_11 : G.blue 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e32 G with r3_8|b3_8
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 588485190945 0 1 4 6 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e58 G with r9_10|b9_10
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167632577974305 0 1 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e13 G with r1_5|b1_5
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 10475492566305 0 1 4 6 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 167632624047120 1 4 6 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e38 G with r4_8|b4_8
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 298906183440 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 652939314465 0 1 5 3 2 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 6958000338960 1 5 4 8 9 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_1 G r1_6))
                        · exact Or.inr (fast10 76594301593345 0 5 4 11 10 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 111325706614800 1 4 5 9 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_1 G r1_6))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 654532834320 1 4 5 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 369522604065 0 1 4 5 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 52813508330785 0 1 11 3 2 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 652922353185 0 1 5 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 653995963920 1 4 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 53504026104865 0 1 11 2 3 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 64361813005345 0 1 11 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · rcases e31 G with r3_7|b3_7
              · rcases e25 G with r2_9|b2_9
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 10475492566305 0 1 4 6 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 167632624047120 1 4 6 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 506961549345 0 1 4 5 3 8 9 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_0 G r0_6))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 620207757345 0 1 4 5 3 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 654532834320 1 4 5 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 132668089304065 0 6 7 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 185853707310625 0 1 5 4 3 2 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 111325706614800 1 4 5 9 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_1 G r1_6))
                        · exact Or.inr (fast10 169347879569185 0 1 5 4 8 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 95221307410465 0 1 5 4 11 10 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 94590215690785 0 1 5 4 11 10 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e1 G with r0_3|b0_3
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 516811886625 0 1 4 6 7 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 369489057825 0 1 4 5 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 148868744937985 0 2 7 6 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 148868946273025 0 3 2 7 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
    · rcases e15 G with r1_7|b1_7
      · rcases e58 G with r9_10|b9_10
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 619355596065 0 1 7 6 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
          · exact Or.inr (fast10 76593764730625 0 5 4 11 10 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 76311370631425 0 5 4 11 10 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
      · exact Or.inr (fast10 148460655957025 0 1 7 2 3 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
  · rcases e11 G with r1_3|b1_3
    · rcases e53 G with r7_9|b7_9
      · rcases e32 G with r3_8|b3_8
        · rcases e58 G with r9_10|b9_10
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167632577974305 0 1 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e10 G with r1_2|b1_2
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 132559975821840 1 2 3 5 4 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 590394765840 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 509109031440 1 2 4 5 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                    · exact Or.inr (fast10 92373852424225 0 1 8 10 11 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 148461259916065 0 1 2 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 148868996596225 0 2 6 7 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 75894909794305 0 5 4 11 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 148804572086785 0 2 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))

theorem b910_518 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (b7_10 : G.blue 7 10) (b1_6 : G.blue 1 6) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · rcases e8 G with r0_10|b0_10
    · rcases e39 G with r4_9|b4_9
      · exact Or.inl (fast9 150907976381985 0 1 4 9 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 150633165583905 0 1 4 6 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
        · exact Or.inr (fast10 167570888261665 0 1 6 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
    · rcases e32 G with r3_8|b3_8
      · rcases e9 G with r0_11|b0_11
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 167469369222945 0 1 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 167332048945185 0 1 9 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e39 G with r4_9|b4_9
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 158330553468705 0 1 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 158626033665825 0 1 4 9 8 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 158772060456225 0 1 4 5 2 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 167331932620065 0 1 9 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 11438630962465 0 1 6 7 2 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11034903930145 0 1 6 7 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
              · rcases e3 G with r0_5|b0_5
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 158331090208545 0 1 4 6 7 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 10412130437665 0 1 6 7 5 4 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 7178025501985 0 1 6 7 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · rcases e49 G with r6_9|b6_9
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 509359576080 1 4 5 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 113868310467600 1 4 5 2 3 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_1 G r1_9))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 369443960865 0 1 4 6 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                · rcases e28 G with r3_4|b3_4
                  · rcases e39 G with r4_9|b4_9
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 579975996705 0 1 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 150770587825680 1 9 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 590142984225 0 1 4 5 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 111703512740880 1 4 5 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 130293010080000 2 3 7 6 4 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_2 G r2_5))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 653966595600 1 4 6 7 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 620492973345 0 1 4 5 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 7324052161825 0 1 6 7 2 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 9239609804065 0 1 6 7 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 436061048865 0 1 4 5 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 413482063905 0 1 4 7 6 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 169905741955105 0 1 6 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 92803556223265 0 1 6 10 11 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 132376322179105 0 1 6 7 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 74320121583120 1 4 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 106141531206945 0 1 4 5 2 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 653964506640 1 4 6 7 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 132147558573345 0 1 9 5 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 167402091782400 2 3 5 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11))
                                            · exact Or.inr (fast10 92876043845665 0 1 6 10 11 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 131981184620065 0 1 6 7 3 2 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 185852956640545 0 1 6 7 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e59 G with r9_11|b9_11
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 130360851793185 0 1 4 5 2 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 620743775265 0 1 5 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 185818630599265 0 2 3 7 6 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 158467992422160 1 9 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11))
                                      · exact Or.inr (fast10 131942564049505 0 2 3 7 6 1 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 111703512740880 1 4 5 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 141386032833825 0 1 4 5 2 3 8 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 130395210404880 1 4 5 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                            · rcases e38 G with r4_8|b4_8
                                              · rcases e20 G with r2_4|b2_4
                                                · rcases e19 G with r1_11|b1_11
                                                  · rcases e6 G with r0_8|b0_8
                                                    · exact Or.inl (fast9 141257183814945 0 1 4 5 2 3 9 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                                    · rcases e51 G with r6_11|b6_11
                                                      · exact Or.inl (fast9 158836618056720 1 4 5 2 3 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_1 G r1_11))
                                                      · exact Or.inr (fast10 76594349635105 0 1 6 11 10 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 131942564049505 0 2 3 7 6 1 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 9523067049505 0 1 6 7 3 2 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 8423555491105 0 1 6 7 2 3 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 7324052161825 0 1 6 7 2 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 132311897669665 0 1 6 7 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 132376322179105 0 1 6 7 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 9239609804065 0 1 6 7 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 95138955722785 0 1 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 92360648787745 0 1 6 10 11 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e31 G with r3_7|b3_7
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 653966595600 1 4 6 7 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e40 G with r4_10|b4_10
                · rcases e28 G with r3_4|b3_4
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 581239529505 0 1 4 6 7 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e34 G with r3_10|b3_10
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 371670085665 0 1 4 5 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 589827366945 0 1 4 6 7 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 95210838324240 1 4 5 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 208176506145 0 1 9 5 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · exact Or.inr (fast10 113285191566625 0 1 6 7 2 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 186115478816545 0 1 6 9 8 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 150932187185185 0 1 6 9 8 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · exact Or.inr (fast10 11034903930145 0 1 6 7 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 167424861601825 0 1 6 9 8 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
            · exact Or.inr (fast10 130040922675745 0 1 6 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e58 G with r9_10|b9_10
        · rcases e41 G with r4_11|b4_11
          · rcases e49 G with r6_9|b6_9
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 95041589755920 1 4 5 3 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 113799608881185 0 1 4 5 3 11 10 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_0 G r0_6))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 76278628841505 0 1 4 11 10 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e20 G with r2_4|b2_4
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167606810268705 0 1 4 2 3 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 148847547982080 2 3 5 7 6 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 74320121583120 1 4 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 8827292968225 0 1 6 7 2 3 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e40 G with r4_10|b4_10
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 106141534344225 0 1 4 2 3 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 132147560662305 0 1 9 3 2 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e31 G with r3_7|b3_7
                                          · exact Or.inl (fast9 57795093357840 1 4 11 10 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_1 G r1_9))
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 130360984880400 1 4 5 3 2 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_1 G r1_9))
                                            · exact Or.inr (fast10 113285225132545 0 2 3 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 185844364245025 0 1 6 7 5 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 169355987936545 0 1 6 7 2 3 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 11026314126625 0 1 6 7 2 3 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 11034903930145 0 1 6 7 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 5524463122465 0 1 6 7 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 580955759905 0 1 6 7 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 169623341262625 0 1 6 9 8 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e43 G with r5_7|b5_7
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 167633448407040 3 5 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
              · exact Or.inr (fast10 169355980072225 0 1 6 7 2 3 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 132559875040545 0 1 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
              · exact Or.inr (fast10 132668374515745 0 1 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 95074520177185 0 1 6 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e38 G with r4_8|b4_8
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150993876774945 0 1 4 8 9 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e39 G with r4_9|b4_9
        · rcases e40 G with r4_10|b4_10
          · rcases e32 G with r3_8|b3_8
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167349112492065 0 1 9 8 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e25 G with r2_9|b2_9
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 92908742207265 0 1 4 10 11 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 113456007631905 0 1 9 2 3 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 92947387475745 0 1 4 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e30 G with r3_6|b3_6
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 74288019432720 1 4 10 11 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 167414975631360 3 5 8 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 132148712005665 0 1 9 7 6 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 113285191566625 0 1 6 7 2 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 11034903930145 0 1 6 7 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e41 G with r4_11|b4_11
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74320120860705 0 1 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 93011819323425 0 1 4 10 11 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 73711681042465 0 1 10 11 7 6 3 2 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 150635834459425 0 1 6 3 2 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                            · exact Or.inr (fast10 132668905768225 0 1 6 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e30 G with r3_6|b3_6
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 88614359220240 1 7 6 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 113869302800640 2 3 6 7 5 11 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_2 G r2_9))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 88476330726945 0 1 4 5 11 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 151066887997200 1 4 5 3 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_1 G r1_10))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 158837613338880 2 3 6 7 4 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11))
                                        · exact Or.inr (fast10 3660931639585 0 1 10 8 9 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 148804571498785 0 1 6 7 9 8 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 186334522131745 0 1 6 3 2 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 148804570450465 0 1 6 7 9 8 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_0 G b0_2))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 92938806976545 0 1 4 10 11 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · exact Or.inr (fast10 95138955135265 0 1 6 7 11 10 8 9 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_5 (b5_0 G b0_5))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 129965720174625 0 1 9 8 4 10 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_0 G r0_5))
              · exact Or.inr (fast10 94589199354145 0 1 6 7 11 10 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_0 G b0_5))
          · rcases e1 G with r0_3|b0_3
            · rcases e25 G with r2_9|b2_9
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 481915410465 0 1 7 6 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                · rcases e53 G with r7_9|b7_9
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 148710390730785 0 1 4 9 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e32 G with r3_8|b3_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74148322056225 0 1 10 11 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 148794853527585 0 1 4 8 9 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 148777671562785 0 1 4 5 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 443799539745 0 1 4 6 7 9 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_0 G r0_3))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 148847796129825 0 1 4 6 7 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 8131507128865 0 1 6 7 8 9 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                        · exact Or.inr (fast10 11017724192545 0 1 6 7 8 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 129764980951585 0 1 6 7 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 8067082619425 0 1 6 7 9 8 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 11430041028385 0 1 6 7 8 9 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 6619677567265 0 1 6 7 8 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 11584657622305 0 1 6 7 2 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
    · exact Or.inr (fast10 94589198797345 0 1 6 7 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
end WildCycles.Offset
