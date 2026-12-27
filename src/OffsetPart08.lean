import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_166 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 113458154591265 0 1 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
  · rcases e27 G with r2_11|b2_11
    · rcases e30 G with r3_6|b3_6
      · exact Or.inl (fast9 5722624526625 0 1 9 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
      · rcases e39 G with r4_9|b4_9
        · rcases e42 G with r5_6|b5_6
          · exact Or.inl (fast9 57794530648320 2 3 11 10 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 148641844300065 0 1 9 4 5 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 6005488879905 0 1 6 7 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 148803440347425 0 1 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 148659102550305 0 1 9 8 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 128866199177505 0 1 9 8 10 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e9 G with r0_11|b0_11
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 146460112849185 0 1 9 8 10 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 167361990911265 0 1 9 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 167138826863905 0 1 8 3 2 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                              · exact Or.inr (fast10 185819196838945 0 1 5 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 94848355336225 0 1 8 9 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e8 G with r0_10|b0_10
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 150839258084385 0 1 9 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 115657144292385 0 1 9 2 3 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 148666003491105 0 1 9 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 115654884882465 0 1 9 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 150866178869025 0 1 9 7 6 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 150839256970785 0 1 9 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 161998650246945 0 1 10 7 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 73669869405985 0 1 10 11 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 175936163637025 0 1 8 6 7 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 150839256970785 0 1 9 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 289281763105 0 1 8 9 7 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 140752112407585 0 1 8 2 3 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 111338613870625 0 1 8 9 10 11 4 5 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_0 G b0_6))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e21 G with r2_5|b2_5
                            · rcases e53 G with r7_9|b7_9
                              · rcases e10 G with r1_2|b1_2
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 95109635457825 0 1 2 3 11 10 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 95140236509985 0 1 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 6834702289185 0 1 9 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 169614255849505 0 1 8 9 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169326493057825 0 1 2 3 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169614004191265 0 1 8 9 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169326522422305 0 1 5 2 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169339377958945 0 1 8 3 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 94560587122465 0 1 5 4 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e53 G with r7_9|b7_9
                · rcases e34 G with r3_10|b3_10
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 8041792833825 0 1 5 4 9 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 113457013754145 0 1 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 8067072690465 0 1 6 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 126814278158625 0 1 10 7 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 73668984666145 0 1 10 11 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 70383334684705 0 1 8 11 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 129949939829025 0 1 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 289468413985 0 1 8 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 57177197205025 0 1 11 10 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 289282746145 0 1 8 9 7 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
        · rcases e21 G with r2_5|b2_5
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 5722632882465 0 1 9 8 10 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · rcases e34 G with r3_10|b3_10
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 5720905443105 0 1 9 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 7921614227745 0 1 9 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 128867809397025 0 1 9 8 10 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e40 G with r4_10|b4_10
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 6820416936225 0 1 9 8 3 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 162878051419920 1 9 8 10 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11))
                              · exact Or.inr (fast10 53357547446305 0 1 11 7 6 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 130032444178465 0 1 8 9 4 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148724422869025 0 1 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · rcases e9 G with r0_11|b0_11
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · exact Or.inr (fast10 113540044521505 0 1 8 9 4 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 186105351995425 0 1 8 9 4 5 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 290072131105 0 1 8 9 4 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
          · exact Or.inr (fast10 290353153825 0 1 8 9 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e46 G with r5_10|b5_10
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 129948536047905 0 1 9 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
        · rcases e21 G with r2_5|b2_5
          · rcases e57 G with r8_11|b8_11
            · rcases e18 G with r1_10|b1_10
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                · exact Or.inr (fast10 105843463128865 0 1 8 9 4 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 70383653446945 0 1 8 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 290353153825 0 1 8 9 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e12 G with r1_4|b1_4
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 130038725052705 0 1 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e48 G with r6_8|b6_8
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 129764719364385 0 1 7 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 113250679735585 0 1 7 3 2 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 150647397705505 0 1 8 6 7 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
        · exact Or.inr (fast10 111053262522145 0 1 4 5 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_167 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e21 G with r2_5|b2_5
    · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
    · rcases e39 G with r4_9|b4_9
      · rcases e19 G with r1_11|b1_11
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 123368646281505 0 1 9 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 129948536047905 0 1 9 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e49 G with r6_9|b6_9
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 53328047507745 0 1 11 4 5 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 123351533521185 0 1 9 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 76375658607105 0 2 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 94794223487265 0 1 9 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e26 G with r2_10|b2_10
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 150839258207265 0 1 9 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 150976693827105 0 1 5 4 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 150977562834465 0 1 7 6 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 123352903878945 0 1 9 4 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 63187659539745 0 1 11 3 2 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 115656037005345 0 1 9 7 6 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 655606707745 0 1 5 4 6 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 113265275913505 0 1 8 3 2 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 148449796310305 0 1 8 3 2 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 6612797900065 0 1 8 3 2 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 11010558084385 0 1 8 3 2 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 60842507012385 0 1 11 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 7986049222945 0 1 8 9 6 7 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
            · exact Or.inr (fast10 94847652366625 0 1 8 9 11 10 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 94794223487265 0 1 9 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 185828325602320 1 8 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
      · exact Or.inr (fast10 289753368865 0 1 8 9 4 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
  · rcases e49 G with r6_9|b6_9
    · rcases e24 G with r2_8|b2_8
      · rcases e59 G with r9_11|b9_11
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 113628527200545 0 1 7 6 9 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e21 G with r2_5|b2_5
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 132393526821120 2 5 4 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 57610670711040 2 3 11 10 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                · rcases e58 G with r9_10|b9_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 92565144168225 0 1 9 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 92567685326625 0 1 9 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 130085973887265 0 1 4 5 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 113491625117985 0 1 9 6 7 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 76100243818785 0 1 9 11 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 6833297525025 0 1 9 5 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 92565144037665 0 1 9 10 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                        · rcases e53 G with r7_9|b7_9
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 6971856029985 0 1 6 7 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e39 G with r4_9|b4_9
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 6834450630945 0 1 9 7 6 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e27 G with r2_11|b2_11
                                                  · rcases e13 G with r1_5|b1_5
                                                    · exact Or.inl (fast9 141106858981665 0 1 5 4 9 8 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                    · rcases e47 G with r5_11|b5_11
                                                      · exact Or.inl (fast9 113490221336865 0 1 9 4 5 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                                      · rcases e26 G with r2_10|b2_10
                                                        · rcases e23 G with r2_7|b2_7
                                                          · rcases e7 G with r0_9|b0_9
                                                            · rcases e10 G with r1_2|b1_2
                                                              · rcases e4 G with r0_6|b0_6
                                                                · exact Or.inl (fast9 7101879436065 0 1 2 3 8 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                                · rcases e20 G with r2_4|b2_4
                                                                  · rcases e42 G with r5_6|b5_6
                                                                    · exact Or.inl (fast9 4757086675200 2 3 8 10 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                                                                    · rcases e46 G with r5_10|b5_10
                                                                      · exact Or.inl (fast9 7237027775265 0 1 2 3 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                                      · rcases e51 G with r6_11|b6_11
                                                                        · exact Or.inl (fast9 130382456439585 0 1 2 3 8 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                                                                        · rcases e1 G with r0_3|b0_3
                                                                          · exact Or.inl (fast9 148846392152865 0 1 2 4 5 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                                          · exact Or.inr (fast10 129756423626785 0 1 8 7 6 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                                                  · exact Or.inr (fast10 167127506179105 0 1 4 2 3 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                              · exact Or.inr (fast10 131944237318945 0 1 2 3 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                            · exact Or.inr (fast10 95286118776865 0 1 4 5 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 167127506175265 0 1 4 3 2 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 167127187416865 0 1 4 6 7 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 113252258497825 0 1 4 3 2 11 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 6834450630945 0 1 9 7 6 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 92940469338145 0 1 6 10 11 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 113473170200865 0 1 9 8 3 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 148723286474785 0 1 8 9 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 148723454267425 0 1 8 9 3 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e23 G with r2_7|b2_7
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 132147558312225 0 1 9 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                          · rcases e50 G with r6_10|b6_10
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 148666002508065 0 1 9 5 4 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 132147708978465 0 1 9 5 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                · rcases e20 G with r2_4|b2_4
                                                  · rcases e13 G with r1_5|b1_5
                                                    · exact Or.inl (fast9 130017337051425 0 1 5 9 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e47 G with r5_11|b5_11
                                                      · exact Or.inl (fast9 94766427539745 0 1 9 5 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                      · exact Or.inr (fast10 131956870561825 0 1 8 3 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 131956864337185 0 1 8 3 2 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 148448408584225 0 1 8 3 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 148448576357665 0 1 8 3 2 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 105568025527585 0 1 8 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 148452066022945 0 1 7 8 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 113473170200865 0 1 9 8 3 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 133590667191585 0 1 4 5 2 3 11 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) r9_10 (r10_0 G r0_10))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 133264379503905 0 1 9 8 2 3 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_6 G r6_11) r6_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 150923663245345 0 1 8 9 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                · exact Or.inr (fast10 169759395561505 0 1 7 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 132231999127585 0 1 8 9 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 76373116860705 0 1 3 11 10 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 76381799069985 0 1 3 11 10 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 148434986812705 0 1 7 3 2 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 111340998295585 0 1 8 9 10 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
            · rcases e50 G with r6_10|b6_10
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 113458406249505 0 1 9 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e39 G with r4_9|b4_9
                  · rcases e32 G with r3_8|b3_8
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 130038775187745 0 1 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 5031109075200 2 3 8 10 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_2 G r2_9))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 10273565210145 0 1 5 4 9 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 10129546171425 0 1 9 2 3 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 148641671058465 0 1 9 2 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 115656892634145 0 1 9 2 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 113490221336865 0 1 9 4 5 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · rcases e58 G with r9_10|b9_10
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 130017334102305 0 1 4 9 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e30 G with r3_6|b3_6
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 150840694566945 0 1 9 4 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e42 G with r5_6|b5_6
                                                  · exact Or.inl (fast9 150839357632545 0 1 9 4 5 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 150869383337505 0 1 9 6 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e34 G with r3_10|b3_10
                                                      · rcases e7 G with r0_9|b0_9
                                                        · rcases e53 G with r7_9|b7_9
                                                          · exact Or.inl (fast9 10137280472865 0 1 9 7 6 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                                                          · rcases e46 G with r5_10|b5_10
                                                            · exact Or.inl (fast9 6803351177505 0 1 9 4 5 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                                            · exact Or.inr (fast10 151076894605345 0 1 4 6 7 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 141465221293345 0 1 4 5 2 3 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 148475413226785 0 1 4 5 2 3 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 75868041087265 0 1 4 11 10 7 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_0 G b0_5))
                                          · exact Or.inr (fast10 113840848371745 0 1 6 4 5 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 591150741025 0 1 6 4 5 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                · exact Or.inr (fast10 111051807369505 0 1 6 7 10 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 169325922637345 0 1 6 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 150648669029665 0 1 8 3 2 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · exact Or.inr (fast10 289753368865 0 1 8 9 4 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
              · rcases e4 G with r0_6|b0_6
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 148723286474785 0 1 8 9 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 150634072851745 0 1 7 3 2 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
        · exact Or.inr (fast10 94847787139105 0 1 8 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 148448576361505 0 1 8 2 3 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 148723538133025 0 1 8 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))

theorem b910_168 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (r3_5 : G.red 3 5) (b4_10 : G.blue 4 10) (b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (b5_6 : G.blue 5 6) (r0_7 : G.red 0 7) (b4_11 : G.blue 4 11) (b1_4 : G.blue 1 4) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · exact Or.inl (fast9 5723318679585 0 1 9 8 10 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
  · rcases e38 G with r4_8|b4_8
    · exact Or.inl (fast9 225760868385 0 1 9 8 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
    · rcases e31 G with r3_7|b3_7
      · rcases e25 G with r2_9|b2_9
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167363601257505 0 1 9 2 3 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e22 G with r2_6|b2_6
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 111276546066465 0 1 9 8 10 11 6 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) r2_7 (r7_0 G r0_7))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57610812294945 0 1 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                · rcases e6 G with r0_8|b0_8
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 208714098465 0 1 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 132187819103265 0 1 9 2 3 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 8068498732065 0 1 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 436346042145 0 1 3 5 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10412158367265 0 1 3 7 6 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 169623414833185 0 1 4 9 8 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e49 G with r6_9|b6_9
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 207861937185 0 1 9 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 9042315470625 0 1 9 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · exact Or.inr (fast10 181421976466465 0 1 3 2 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 225761985825 0 1 9 8 2 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 176431217062945 0 1 3 2 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 175945893164065 0 1 3 2 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 208714098465 0 1 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 224688245025 0 1 9 8 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 57838015086625 0 1 11 10 5 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 111714368684065 0 1 4 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e49 G with r6_9|b6_9
              · rcases e16 G with r1_8|b1_8
                · rcases e54 G with r7_10|b7_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 289382429985 0 1 8 9 2 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57747563350305 0 1 11 10 8 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 6834702289185 0 1 9 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 94847641880865 0 1 8 9 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 176574783780385 0 1 4 5 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 181421151066145 0 1 4 5 10 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 7929918949665 0 1 9 6 7 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 185830456198945 0 1 8 4 5 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e34 G with r3_10|b3_10
                · rcases e11 G with r1_3|b1_3
                  · rcases e6 G with r0_8|b0_8
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 131981492892705 0 1 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 148805852869665 0 1 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 8068498732065 0 1 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 590025668385 0 1 3 5 4 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 444533651745 0 1 3 5 4 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 9240893736225 0 1 5 3 2 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 181421151066145 0 1 4 5 10 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 176355773028385 0 1 5 4 8 9 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 88622493820705 0 1 4 5 11 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 176364335936545 0 1 3 2 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186178343241505 0 1 4 8 9 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e14 G with r1_6|b1_6
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 10412158366305 0 2 3 7 6 1 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e48 G with r6_8|b6_8
              · rcases e53 G with r7_9|b7_9
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 370498636065 0 1 6 7 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 169758586799905 0 1 4 5 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169738517055265 0 1 4 6 7 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169758649714465 0 1 4 6 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e9 G with r0_11|b0_11
            · rcases e48 G with r6_8|b6_8
              · rcases e54 G with r7_10|b7_10
                · rcases e1 G with r0_3|b0_3
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 167333810429985 0 1 9 4 5 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 225041682465 0 1 9 8 6 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · exact Or.inr (fast10 57902439604480 2 3 11 10 5 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_2 G b2_9))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 4627659524385 0 1 9 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 113799509354785 0 1 6 4 5 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 132231741990160 1 4 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
              · exact Or.inr (fast10 92947558328080 1 4 5 10 11 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_1 G b1_6))
            · exact Or.inr (fast10 176428721477665 0 1 6 5 4 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
      · rcases e9 G with r0_11|b0_11
        · rcases e25 G with r2_9|b2_9
          · rcases e10 G with r1_2|b1_2
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 167569306682145 0 1 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e27 G with r2_11|b2_11
                · rcases e8 G with r0_10|b0_10
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 167157526709025 0 1 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 517817647905 0 1 2 3 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167569273128225 0 1 6 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 9931849089825 0 1 2 3 5 4 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_8 r8_10 (r10_0 G r0_10))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 111274022176545 0 1 9 8 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 167363685123105 0 1 9 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 150634261345825 0 1 4 7 6 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                · exact Or.inr (fast10 298661934625 0 1 4 9 8 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                          · exact Or.inr (fast10 111712238006305 0 1 4 5 10 11 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169687547871265 0 1 4 8 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 186187713552640 2 3 7 6 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 224689485345 0 1 9 8 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 167127218275105 0 1 2 3 7 6 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
          · exact Or.inr (fast10 130469099741440 2 3 7 6 5 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9))
        · rcases e25 G with r2_9|b2_9
          · rcases e14 G with r1_6|b1_6
            · rcases e26 G with r2_10|b2_10
              · rcases e49 G with r6_9|b6_9
                · rcases e7 G with r0_9|b0_9
                  · rcases e10 G with r1_2|b1_2
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 113903690318625 0 1 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 620494209825 0 1 2 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 483592127265 0 1 2 3 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 22607918625 0 1 6 7 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 76512560677665 0 1 2 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 7238144001825 0 1 6 7 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 186042540171520 2 3 9 8 4 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_2 G b2_11))
                            · exact Or.inr (fast10 176220511893025 0 1 4 9 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818916799265 0 1 2 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57747563350305 0 1 11 10 8 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 53503858327585 0 1 11 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 185969240653825 0 9 8 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 57610946478705 0 2 11 10 8 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 176284617640225 0 1 4 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 185819164014625 0 1 4 5 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e24 G with r2_8|b2_8
              · rcases e26 G with r2_10|b2_10
                · rcases e49 G with r6_9|b6_9
                  · rcases e32 G with r3_8|b3_8
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57683960923425 0 1 11 10 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 225760991265 0 1 9 8 3 5 4 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 185819201754145 0 1 4 2 3 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185844367839265 0 1 6 7 3 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e33 G with r3_9|b3_9
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 517817525025 0 1 2 4 5 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                        · exact Or.inr (fast10 185819201754145 0 1 4 2 3 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 176365376131105 0 1 6 7 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818916799265 0 1 2 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185819164014625 0 1 4 5 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 175953059272225 0 1 6 7 3 2 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 130469099741440 2 3 7 6 5 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9))

theorem b910_169 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (r3_5 : G.red 3 5) (b4_10 : G.blue 4 10) (b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (b5_6 : G.blue 5 6) (r0_7 : G.red 0 7) (b4_11 : G.blue 4 11) (b1_4 : G.blue 1 4) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e3 G with r0_5|b0_5
    · rcases e8 G with r0_10|b0_10
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 148667407272225 0 1 9 6 7 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e32 G with r3_8|b3_8
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 207575484705 0 1 9 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 151132752065025 0 2 3 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e11 G with r1_3|b1_3
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 150995849981985 0 1 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 233346991905 0 1 9 6 7 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 7929918949665 0 1 9 6 7 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 144699433427200 2 3 10 4 5 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                · rcases e6 G with r0_8|b0_8
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 233346991905 0 1 9 6 7 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 6834702289185 0 1 9 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 113612774056720 1 3 2 8 9 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_1 G b1_4))
                      · exact Or.inr (fast10 105916485083920 1 3 2 8 9 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6))
                  · exact Or.inr (fast10 141400263242785 0 1 3 2 7 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · rcases e59 G with r9_11|b9_11
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 509360812545 0 2 3 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
              · rcases e18 G with r1_10|b1_10
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 207575484705 0 1 9 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 224790611745 0 1 9 8 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 434923145505 0 1 6 7 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 3798203891745 0 1 10 8 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 130032978960640 2 3 8 9 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_2 G b2_7))
                          · exact Or.inr (fast10 727548397345 0 1 4 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 186107213390080 2 3 8 9 5 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e39 G with r4_9|b4_9
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 444684644865 0 2 3 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 108854240376865 0 1 10 4 5 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 130032978960640 2 3 8 9 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 94848607002880 2 3 8 9 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
      · exact Or.inr (fast10 169326489601825 0 1 4 5 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 92361285920545 0 1 4 10 11 3 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
  · rcases e34 G with r3_10|b3_10
    · rcases e44 G with r5_8|b5_8
      · rcases e8 G with r0_10|b0_10
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 225893705505 0 1 9 8 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e6 G with r0_8|b0_8
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 224688245025 0 1 9 8 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e18 G with r1_10|b1_10
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 150656300102145 0 2 3 5 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 7928515168545 0 1 9 4 5 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167559563326065 0 2 3 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 4842978292305 0 2 3 10 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_1 G r1_10) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 176220193134625 0 1 4 9 8 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                · rcases e38 G with r4_8|b4_8
                  · rcases e4 G with r0_6|b0_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 76111123341345 0 1 9 11 10 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 148657564311585 0 1 9 8 5 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 238527332385 0 1 9 3 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 169875959084560 1 4 5 6 7 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 88375516440865 0 1 4 5 11 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 108854240376865 0 1 10 4 5 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 169614248150800 1 4 8 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
            · exact Or.inr (fast10 88622493820705 0 1 4 5 11 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 169326489601825 0 1 4 5 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 57757267206400 2 3 11 10 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
    · rcases e6 G with r0_8|b0_8
      · rcases e38 G with r4_8|b4_8
        · rcases e9 G with r0_11|b0_11
          · rcases e4 G with r0_6|b0_6
            · rcases e44 G with r5_8|b5_8
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 32368902945 0 1 2 3 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 4625687546145 0 1 9 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e16 G with r1_8|b1_8
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 225643425825 0 1 9 8 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 148847554343440 1 2 3 7 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
                      · exact Or.inr (fast10 93020543660560 1 2 3 10 11 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 111738029032225 0 1 2 3 10 11 4 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 74249941623040 2 3 10 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 94560588101665 0 1 4 5 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 185819164018465 0 1 4 5 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 74249940640000 2 3 10 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
      · exact Or.inr (fast10 5061484959265 0 1 4 10 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_170 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (r3_5 : G.red 3 5) (b4_10 : G.blue 4 10) (b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (b5_6 : G.blue 5 6) (b0_7 : G.blue 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e10 G with r1_2|b1_2
  · rcases e18 G with r1_10|b1_10
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 224688245025 0 1 9 8 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
      · rcases e25 G with r2_9|b2_9
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 113902537224720 1 2 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
          · rcases e30 G with r3_6|b3_6
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 224790147105 0 1 9 8 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 4627407866145 0 1 9 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e16 G with r1_8|b1_8
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 92373589723425 0 1 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 581518248225 0 1 5 3 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 223479167265 0 1 9 8 4 5 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                          · exact Or.inr (fast10 111053513193505 0 1 5 4 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 113839521267745 0 1 5 6 7 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                  · exact Or.inr (fast10 111341281411105 0 1 8 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e45 G with r5_9|b5_9
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57608403716385 0 1 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e26 G with r2_10|b2_10
                  · rcases e38 G with r4_8|b4_8
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 132166176475425 0 1 9 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 3951376684065 0 1 10 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e32 G with r3_8|b3_8
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167155837846305 0 1 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 3796757743905 0 1 10 8 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 233946024225 0 1 9 5 4 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 53465485514785 0 1 11 5 4 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 53504140214305 0 1 11 5 4 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 53502513805345 0 1 11 4 5 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 444685370145 0 1 2 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 4831847215905 0 1 2 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 132166176475425 0 1 9 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 9238479067425 0 1 4 5 3 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 3935632918305 0 1 10 8 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 3669919533345 0 1 10 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 57902439596065 0 1 11 10 5 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_0 G b0_9))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e13 G with r1_5|b1_5
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 132375190194465 0 1 5 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 52805167839265 0 1 11 5 4 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 111053513193505 0 1 5 4 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 9238479067425 0 1 4 5 3 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 105916729096225 0 1 4 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 52805172151585 0 1 11 3 2 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 53148769533985 0 1 11 3 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 59376472114465 0 1 11 3 2 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e19 G with r1_11|b1_11
                · rcases e24 G with r2_8|b2_8
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 3659319904545 0 1 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e6 G with r0_8|b0_8
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 131980054573665 0 2 3 5 4 1 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e57 G with r8_11|b8_11
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 4754537805345 0 1 8 10 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 4625687546145 0 1 9 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 57756119730465 0 1 11 10 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 132305014423585 0 1 4 8 9 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 123517509271585 0 1 4 5 9 8 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 130088809234465 0 1 4 5 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 95220021018625 0 7 6 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 123435907121185 0 1 8 9 4 5 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 130404929839360 2 3 6 7 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_2 G b2_8))
                · rcases e24 G with r2_8|b2_8
                  · rcases e38 G with r4_8|b4_8
                    · rcases e26 G with r2_10|b2_10
                      · rcases e6 G with r0_8|b0_8
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 111297752466465 0 1 9 2 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 4642867537185 0 1 9 10 2 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 3667910956065 0 1 10 2 9 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                              · exact Or.inr (fast10 57520507297825 0 1 11 10 9 5 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                        · exact Or.inr (fast10 53439686459425 0 1 11 3 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 59376472114465 0 1 11 3 2 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 57684254851105 0 1 11 10 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 53286057624865 0 1 11 3 2 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
        · rcases e44 G with r5_8|b5_8
          · rcases e7 G with r0_9|b0_9
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 93011819495985 0 2 1 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 149078320104225 0 1 2 3 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 93013791474225 0 2 1 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 8349420958305 0 2 3 5 4 1 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 646263620385 0 1 2 3 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 88513525802785 0 1 4 5 11 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 106214629537825 0 1 4 5 6 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 88376086857505 0 1 4 5 11 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 105899557860385 0 1 3 2 9 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 123435901019425 0 1 8 9 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 130430158604545 0 7 6 5 4 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 57902190895360 2 3 11 10 4 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_2 G b2_9))
    · rcases e22 G with r2_6|b2_6
      · rcases e39 G with r4_9|b4_9
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 627945530640 1 8 7 6 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_1 G r1_9))
          · rcases e33 G with r3_9|b3_9
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 76100243818785 0 1 9 11 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · exact Or.inr (fast10 94848606994465 0 1 8 9 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 105843722309665 0 1 8 9 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e33 G with r3_9|b3_9
          · rcases e6 G with r0_8|b0_8
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 131980055692065 0 1 2 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e44 G with r5_8|b5_8
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 208177350945 0 1 9 3 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 40924042785 0 1 4 5 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 4831847215905 0 1 2 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 233344895265 0 1 9 6 7 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e20 G with r2_4|b2_4
                              · rcases e57 G with r8_11|b8_11
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 158845076005665 0 1 2 4 5 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 40924165665 0 1 3 5 4 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 32368780065 0 1 2 4 5 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e25 G with r2_9|b2_9
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 132187651310625 0 1 9 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e21 G with r2_5|b2_5
                                                · rcases e14 G with r1_6|b1_6
                                                  · exact Or.inl (fast9 588467500065 0 1 6 2 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e50 G with r6_10|b6_10
                                                    · exact Or.inl (fast9 148680325727265 0 1 9 2 7 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                    · rcases e38 G with r4_8|b4_8
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 150663163429665 0 1 2 3 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                                        · rcases e19 G with r1_11|b1_11
                                                          · exact Or.inl (fast9 53137343277345 0 1 11 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                                          · rcases e3 G with r0_5|b0_5
                                                            · exact Or.inl (fast9 508224897825 0 1 2 6 7 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                                                            · rcases e16 G with r1_8|b1_8
                                                              · rcases e27 G with r2_11|b2_11
                                                                · rcases e48 G with r6_8|b6_8
                                                                  · rcases e55 G with r7_11|b7_11
                                                                    · exact Or.inl (fast9 132187902968865 0 1 9 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                    · rcases e54 G with r7_10|b7_10
                                                                      · exact Or.inl (fast9 148680577385505 0 1 9 2 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 76417797271585 0 1 3 11 10 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                                  · exact Or.inr (fast10 70886981251105 0 1 3 11 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 98958351741985 0 1 3 2 11 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 132232000110625 0 1 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 70951405760545 0 1 3 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 148436910748705 0 1 3 2 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 186161171018785 0 1 3 2 9 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186178350886945 0 1 3 8 9 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 185818915812385 0 1 3 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 109434312589345 0 1 10 4 5 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 73670123279905 0 1 10 11 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 70951400330785 0 1 4 11 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 108854495368225 0 1 10 2 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 74112504758305 0 1 10 11 4 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e30 G with r3_6|b3_6
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 224789559585 0 1 9 8 7 6 3 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_2 G r2_5) (r2_0 G r0_2))
                · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 74328812572705 0 1 10 11 3 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 74082440138785 0 1 10 11 3 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 108854492035105 0 1 10 4 5 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 94560844202785 0 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_171 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (r3_5 : G.red 3 5) (b4_10 : G.blue 4 10) (b5_11 : G.blue 5 11) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (r1_2 : G.red 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · exact Or.inl (fast9 113902537224720 1 2 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 167568154313505 0 1 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e14 G with r1_6|b1_6
      · rcases e7 G with r0_9|b0_9
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 620207878785 0 2 3 5 4 7 6 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_0 G r0_9))
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 113903941976625 0 2 1 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 8068251267600 1 2 3 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
              · rcases e22 G with r2_6|b2_6
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 148803592139280 1 2 3 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_1 G r1_6))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 290318214945 0 1 8 9 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 9239603972385 0 1 6 7 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 8349420836385 0 1 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 8350540518945 0 1 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 92784185870625 0 1 8 10 11 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e20 G with r2_4|b2_4
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 5720905324065 0 1 9 8 10 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 92990345344545 0 1 8 10 11 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 141245641107745 0 1 4 5 7 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 8349470971425 0 1 6 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 8349473068065 0 1 6 2 3 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 185819201754145 0 1 4 2 3 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 141400641590305 0 1 4 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 176576042067745 0 1 4 5 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176430013192225 0 1 4 5 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 8349420958305 0 2 3 5 4 1 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 108854494385185 0 1 10 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e42 G with r5_6|b5_6
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 8349473068065 0 1 6 2 3 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 146237886264865 0 1 4 5 10 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 183620140767265 0 1 4 5 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 186252330760225 0 1 4 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e1 G with r0_3|b0_3
                        · rcases e33 G with r3_9|b3_9
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 7176895894305 0 1 2 4 5 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 344729348385 0 1 6 7 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                              · exact Or.inr (fast10 186106679590945 0 1 8 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 414872511345 0 3 2 4 5 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_1 G r1_9) r1_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 105843722309665 0 1 8 9 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (fast10 158618888937505 0 1 8 9 7 6 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
                          · exact Or.inr (fast10 140751538661665 0 1 8 7 6 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 10411057370145 0 1 6 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 169338833635105 0 1 8 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e25 G with r2_9|b2_9
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10411057370145 0 1 6 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 169338833635105 0 1 8 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 123435901019425 0 1 8 9 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 158620130432545 0 1 8 9 3 2 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
                · rcases e39 G with r4_9|b4_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3659319904545 0 1 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 414871532145 0 2 3 5 4 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_1 G r1_9) r1_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 108854492035105 0 1 10 4 5 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e34 G with r3_10|b3_10
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 8065953007905 0 1 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 176219941476385 0 1 4 9 8 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 74185264472320 2 3 10 11 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                    · exact Or.inr (fast10 176503376131105 0 1 3 2 6 7 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_0 G b0_11))
        · rcases e23 G with r2_7|b2_7
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 10411845899280 1 6 7 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
            · exact Or.inr (fast10 74395399094305 0 1 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e34 G with r3_10|b3_10
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 8065953007905 0 1 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 88688931596065 0 1 4 5 11 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57608403716385 0 1 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 4831895914785 0 1 6 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 60101746819105 0 1 11 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e23 G with r2_7|b2_7
        · rcases e3 G with r0_5|b0_5
          · rcases e58 G with r9_10|b9_10
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 113800620540705 0 1 2 7 6 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 7178057417505 0 1 2 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 95138903753505 0 1 2 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57608403716385 0 1 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 76373118419745 0 1 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 507973731105 0 1 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 6005447983905 0 1 2 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 7099590918945 0 1 2 3 8 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 413483373345 0 1 2 7 6 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 183907909116160 2 3 8 9 6 7 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11))
                                  · exact Or.inr (fast10 106279021610785 0 1 6 4 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 4625687546145 0 1 9 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 76373118419745 0 1 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 140760095041825 0 1 6 7 8 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 88541875317025 0 1 6 7 11 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 4625689765665 0 1 9 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 176356776712225 0 1 6 7 8 9 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 111274022176545 0 1 9 8 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e2 G with r0_4|b0_4
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 8065957569345 0 3 2 1 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 186252389711905 0 1 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 140760097384225 0 1 6 7 8 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 158764599058465 0 1 6 7 8 9 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
            · exact Or.inr (fast10 184053367570465 0 1 6 7 8 9 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
          · rcases e39 G with r4_9|b4_9
            · rcases e58 G with r9_10|b9_10
              · rcases e32 G with r3_8|b3_8
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 111276277631265 0 1 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57608403716385 0 1 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 148805856272640 2 3 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 7099589935905 0 1 2 3 8 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 414586321185 0 1 3 5 4 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 6834702289185 0 1 9 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 10411006378785 0 1 2 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e21 G with r2_5|b2_5
                                            · rcases e5 G with r0_7|b0_7
                                              · exact Or.inl (fast9 483592127265 0 1 2 3 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e27 G with r2_11|b2_11
                                                · rcases e37 G with r4_7|b4_7
                                                  · exact Or.inl (fast9 207575484705 0 1 9 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e12 G with r1_4|b1_4
                                                    · exact Or.inl (fast9 141244298909985 0 1 4 5 3 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                    · rcases e22 G with r2_6|b2_6
                                                      · rcases e43 G with r5_7|b5_7
                                                        · exact Or.inl (fast9 225357879585 0 1 9 8 3 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                        · rcases e26 G with r2_10|b2_10
                                                          · rcases e7 G with r0_9|b0_9
                                                            · rcases e15 G with r1_7|b1_7
                                                              · exact Or.inl (fast9 149079120172065 0 1 7 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                              · rcases e13 G with r1_5|b1_5
                                                                · exact Or.inl (fast9 149078318011425 0 1 5 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                                · rcases e18 G with r1_10|b1_10
                                                                  · exact Or.inl (fast9 3951376561185 0 1 10 2 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e53 G with r7_9|b7_9
                                                                    · rcases e4 G with r0_6|b0_6
                                                                      · exact Or.inl (fast9 483340469025 0 1 2 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                                      · rcases e38 G with r4_8|b4_8
                                                                        · exact Or.inl (fast9 9444638737185 0 1 2 3 5 4 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                                        · rcases e30 G with r3_6|b3_6
                                                                          · exact Or.inl (fast9 620745745185 0 1 2 4 5 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                                          · exact Or.inr (fast10 169351978627105 0 1 3 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                                                    · rcases e6 G with r0_8|b0_8
                                                                      · exact Or.inl (fast9 9315789718305 0 1 2 3 5 4 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 71032439713825 0 1 3 11 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 71096864223265 0 1 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 181421724808225 0 1 3 2 10 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 150635868992545 0 1 3 2 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 98958603400225 0 1 3 2 11 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 167127757960225 0 1 3 2 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 176219951214625 0 1 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 70740135718945 0 1 3 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 175945073308705 0 1 3 2 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 132239420096545 0 1 6 9 8 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 158764600690465 0 1 6 7 8 9 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_0 G b0_5))
                · exact Or.inr (fast10 131964005343265 0 1 6 7 8 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 184053367570465 0 1 6 7 8 9 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 167560694136865 0 1 6 7 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
        · rcases e8 G with r0_10|b0_10
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 10411006378785 0 1 2 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e42 G with r5_6|b5_6
              · rcases e34 G with r3_10|b3_10
                · rcases e16 G with r1_8|b1_8
                  · rcases e24 G with r2_8|b2_8
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 150635077976865 0 1 2 3 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 150993993990945 0 1 2 8 9 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 10258653119265 0 1 2 8 9 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 10183373129505 0 1 8 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 176356776712225 0 1 6 7 8 9 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 131942530508065 0 1 6 7 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 176429800621345 0 1 6 7 2 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 176211603331105 0 1 8 9 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 183619575899425 0 1 6 7 2 3 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 10411005260385 0 2 3 5 4 1 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e7 G with r0_9|b0_9
                  · rcases e34 G with r3_10|b3_10
                    · rcases e24 G with r2_8|b2_8
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 8349421953825 0 1 2 4 5 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 176356776712225 0 1 6 7 8 9 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 175953624143905 0 1 4 5 6 7 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 185819164018465 0 1 4 5 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 88688931596065 0 1 4 5 11 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 134141551666465 0 1 6 7 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_0 G b0_10))

theorem b910_172 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (r3_5 : G.red 3 5) (b4_10 : G.blue 4 10) (b5_11 : G.blue 5 11) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b1_2 : G.blue 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · rcases e6 G with r0_8|b0_8
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 8068502925825 0 2 3 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
      · rcases e33 G with r3_9|b3_9
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 132186214121505 0 1 9 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 130041274970625 0 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · rcases e2 G with r0_4|b0_4
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 132186212685345 0 1 9 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e7 G with r0_9|b0_9
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 148805857063425 0 2 3 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e32 G with r3_8|b3_8
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57677124821025 0 1 11 10 8 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 436345128705 0 4 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 76098239557665 0 1 9 11 10 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 4831847199345 0 2 3 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 109369636430080 2 3 10 4 5 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                                · exact Or.inr (fast10 70740135719440 1 2 3 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167568152347905 0 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 175945073312545 0 1 2 3 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 60101746827520 2 3 11 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 88689045029665 0 1 2 3 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e25 G with r2_9|b2_9
                · rcases e38 G with r4_8|b4_8
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 4625687546145 0 1 9 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 451566654465 0 7 6 2 3 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 167633983505185 0 1 2 6 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                  · exact Or.inr (fast10 94598920291105 0 1 2 3 11 10 6 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_0 G b0_4))
                · exact Or.inr (fast10 167423848874785 0 1 2 9 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57608403716385 0 1 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 176219951215120 1 2 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_1 G b1_11))
    · exact Or.inr (fast10 88006436799265 0 1 2 3 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
  · rcases e50 G with r6_10|b6_10
    · rcases e42 G with r5_6|b5_6
      · exact Or.inl (fast9 5721004476705 0 1 9 8 10 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
      · exact Or.inr (fast10 94560844202785 0 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 96759865361185 0 1 2 3 11 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))

theorem b910_173 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (r3_5 : G.red 3 5) (b4_10 : G.blue 4 10) (b5_11 : G.blue 5 11) (b7_8 : G.blue 7 8) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e4 G with r0_6|b0_6
    · rcases e11 G with r1_3|b1_3
      · rcases e55 G with r7_11|b7_11
        · exact Or.inl (fast9 111276025973025 0 1 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e24 G with r2_8|b2_8
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 113284061935905 0 1 3 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167568182625105 0 6 2 3 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e13 G with r1_5|b1_5
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 7724652840225 0 1 5 3 2 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 148459993711905 0 1 5 3 2 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e26 G with r2_10|b2_10
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 6006662771745 0 1 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 588449727345 0 6 2 3 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 442537162785 0 1 3 5 4 9 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_0 G r0_6))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 111070152762225 0 3 2 8 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 57837481304065 0 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 60036470997025 0 1 11 6 7 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 88624620520225 0 1 2 3 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 130404678172705 0 1 7 6 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 64279898824960 2 3 11 6 7 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_2 G b2_10))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 10411839607905 0 6 7 2 3 1 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 176293111109665 0 1 4 5 9 8 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 169696175521825 0 1 4 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 186115549560865 0 1 5 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 8068247073345 0 2 3 1 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
            · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
      · rcases e9 G with r0_11|b0_11
        · rcases e5 G with r0_7|b0_7
          · rcases e14 G with r1_6|b1_6
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 223495944225 0 1 9 8 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 167569021469265 0 2 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e50 G with r6_10|b6_10
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 5721006573345 0 1 9 8 10 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · exact Or.inr (fast10 654288827425 0 1 3 2 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 57765791146240 2 3 11 10 6 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
            · exact Or.inr (fast10 57692591038480 1 3 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
          · exact Or.inr (fast10 76457404936225 0 1 3 11 10 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
        · rcases e24 G with r2_8|b2_8
          · rcases e33 G with r3_9|b3_9
            · rcases e23 G with r2_7|b2_7
              · rcases e14 G with r1_6|b1_6
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 111276042749985 0 1 9 8 10 11 7 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_6 (r6_0 G r0_6))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 433851036705 0 1 6 2 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 6142927341345 0 1 6 7 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 76447743619105 0 1 3 11 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 71096864223265 0 1 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 186252388728865 0 1 6 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 5721053755425 0 1 9 8 10 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                · exact Or.inr (fast10 185818916795425 0 1 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176219951214625 0 1 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 175945073308705 0 1 3 2 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
    · rcases e12 G with r1_4|b1_4
      · rcases e19 G with r1_11|b1_11
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 167568152347920 1 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e34 G with r3_10|b3_10
            · rcases e2 G with r0_4|b0_4
              · rcases e16 G with r1_8|b1_8
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 57176624224545 0 1 11 10 3 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 4411024307745 0 1 8 10 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 60101746827520 2 3 11 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 123433241896225 0 1 8 9 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 70886727243265 0 4 5 11 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 74395399102720 2 3 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
        · exact Or.inr (fast10 57692591030305 0 1 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 92876962988065 0 1 4 10 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 57692591038720 2 3 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))

theorem b910_174 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (r5_6 : G.red 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 8836732957185 0 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
  · rcases e39 G with r4_9|b4_9
    · exact Or.inl (fast9 9042891374625 0 1 9 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 5722632882465 0 1 9 8 10 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_0 G r0_2))
      · rcases e5 G with r0_7|b0_7
        · rcases e52 G with r7_8|b7_8
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 224789006625 0 1 9 8 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e41 G with r4_11|b4_11
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 61613291077665 0 1 11 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 92567693033505 0 1 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 111274172547105 0 1 9 8 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 57518377572385 0 1 11 10 9 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_0 G b0_6))
              · rcases e8 G with r0_10|b0_10
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 10411592450145 0 7 6 5 4 1 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 10120393654305 0 1 9 8 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_0 G r0_10))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 167351090675745 0 1 9 8 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e53 G with r7_9|b7_9
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 10137287196705 0 1 9 7 6 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 167497013670465 0 2 3 1 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 111276035407905 0 1 9 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 167422925498145 0 1 7 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 165507370075425 0 1 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 97200277293345 0 1 7 6 11 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 92360967162145 0 1 4 10 11 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
                                          · exact Or.inr (fast10 130330793423905 0 1 3 2 4 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 589293901345 0 1 7 6 3 2 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 111639095882785 0 1 3 2 10 11 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                            · exact Or.inr (fast10 57765005697280 2 3 11 10 4 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5))
                          · exact Or.inr (fast10 95147545534720 2 3 6 7 11 10 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e58 G with r9_10|b9_10
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 5941063878945 0 1 6 7 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 8131497199905 0 1 6 7 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 148870331891745 0 1 6 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 186113824360225 0 1 4 9 8 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 8131497199905 0 1 6 7 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 7178302785825 0 1 5 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 186324274926625 0 1 5 2 3 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186259851150625 0 1 4 5 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176220763547425 0 1 4 9 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 10258646839905 0 2 3 8 9 1 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 186397290095905 0 1 4 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 94783217371425 0 1 9 8 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 176510328063265 0 1 6 3 2 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 185818597053985 0 1 6 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e13 G with r1_5|b1_5
                  · rcases e14 G with r1_6|b1_6
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 148461251987745 0 1 5 6 7 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 95148344082465 0 1 6 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 7187414188065 0 1 6 5 4 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 7723763665185 0 1 5 6 7 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 590395486785 0 2 3 1 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 129778144250145 0 1 5 6 7 10 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 169758591235105 0 1 3 2 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169840192402465 0 1 3 2 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169612562232865 0 1 8 9 4 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169325671962145 0 1 7 6 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e12 G with r1_4|b1_4
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 8351115313185 0 1 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 169463109932545 0 9 7 6 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169601111652385 0 1 4 9 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169612560140065 0 1 8 9 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 130332195029025 0 1 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 169874603590945 0 1 6 3 2 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e32 G with r3_8|b3_8
                      · rcases e23 G with r2_7|b2_7
                        · rcases e57 G with r8_11|b8_11
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 40353629985 0 1 4 5 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 111287971383585 0 1 9 7 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 169670119555105 0 1 5 4 9 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169840190313505 0 1 5 2 3 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169326522418465 0 1 5 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169831600509985 0 1 5 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169327059162145 0 1 5 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e26 G with r2_10|b2_10
            · rcases e58 G with r9_10|b9_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 4606762812705 0 1 9 10 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_2 G r2_10) r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 8286690803745 0 1 4 5 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 92567693033505 0 1 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 6805250917665 0 1 9 3 2 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 9302954019105 0 1 6 5 4 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 111276035407905 0 1 9 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 111640211095665 0 5 6 7 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 4987899880305 0 3 2 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 53211432462625 0 1 11 7 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 728118813985 0 1 4 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 169769320010785 0 1 4 2 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 111640211095665 0 5 6 7 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 176283485562640 1 6 7 8 9 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_1 G b1_11))
                    · exact Or.inr (fast10 298091514145 0 1 4 9 8 7 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 57545996181760 2 3 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (fast10 169622873800960 2 5 4 9 8 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10))
        · rcases e19 G with r1_11|b1_11
          · rcases e57 G with r8_11|b8_11
            · rcases e58 G with r9_10|b9_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 4605655648545 0 1 9 10 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 8286690803745 0 1 4 5 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 94783351556385 0 1 9 8 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 9021416278305 0 1 9 8 5 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                        · exact Or.inr (fast10 129745211852065 0 1 4 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 299194615585 0 1 4 9 8 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e13 G with r1_5|b1_5
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167342500741185 0 8 9 1 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 186367814878465 0 7 6 3 2 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 130088808251425 0 1 5 4 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e12 G with r1_4|b1_4
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10112624558145 0 8 9 1 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 169840779608065 0 7 6 3 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 111640208999025 0 2 6 7 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (fast10 105852304586785 0 1 4 9 8 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e34 G with r3_10|b3_10
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 7921614227745 0 1 9 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 53294795210785 0 1 11 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 57177447880225 0 1 11 10 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_175 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (r2_6 : G.red 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 111640208999025 0 2 6 7 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
  · rcases e5 G with r0_7|b0_7
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 9042885887265 0 1 9 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
      · rcases e52 G with r7_8|b7_8
        · rcases e28 G with r3_4|b3_4
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 208713115425 0 1 9 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 113290505368065 0 2 3 4 5 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e15 G with r1_7|b1_7
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 111068660074785 0 1 7 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 39535994145 0 1 7 6 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e4 G with r0_6|b0_6
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 40923059745 0 1 5 4 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 589283419425 0 1 7 6 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 113474529134625 0 1 9 8 7 11 10 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_0 G r0_6))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 5722624530465 0 1 9 8 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 53430558564385 0 1 11 7 6 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 5723312911905 0 1 9 8 10 2 3 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 53148516892705 0 1 11 3 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 224781764385 0 1 9 8 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                          · exact Or.inr (fast10 57690010838305 0 1 11 10 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 225888790305 0 1 9 8 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 186187428347920 1 7 6 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 5723446601505 0 1 9 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e2 G with r0_4|b0_4
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 129967061532705 0 1 9 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e24 G with r2_8|b2_8
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 76112843507745 0 1 9 11 10 7 6 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_0 G r0_8))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 148460712559905 0 1 7 6 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 7723232593185 0 1 7 6 2 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 224790120225 0 1 9 8 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 5722624530465 0 1 9 8 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 443514683985 0 2 6 7 1 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 111276025973025 0 1 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 53430558564385 0 1 11 7 6 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 53285668298785 0 1 11 4 5 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167351085434145 0 1 9 8 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 225894074145 0 1 9 8 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 176541213820705 0 1 7 6 5 4 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 186324863975440 1 7 6 4 5 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 224790120225 0 1 9 8 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 111276025973025 0 1 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · exact Or.inr (fast10 113912534237440 2 5 4 6 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 111276025973025 0 1 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 94783351556385 0 1 9 8 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                · rcases e53 G with r7_9|b7_9
                  · rcases e18 G with r1_10|b1_10
                    · rcases e43 G with r5_7|b5_7
                      · rcases e25 G with r2_9|b2_9
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 132187287846945 0 1 9 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 5722514917665 0 1 9 8 10 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 132187902968865 0 1 9 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 3661586499105 0 1 10 8 9 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 246515500065 0 1 9 2 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 53293122936865 0 1 11 7 6 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 53137479726625 0 1 11 8 9 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 53139610427425 0 1 11 8 9 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 74101215096865 0 1 10 11 8 9 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 53139073564705 0 1 11 8 9 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_0 G b0_4))
        · rcases e3 G with r0_5|b0_5
          · rcases e40 G with r4_10|b4_10
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 7904444285985 0 1 9 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e12 G with r1_4|b1_4
                · rcases e46 G with r5_10|b5_10
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 8798082385185 0 1 4 3 2 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 4438144288545 0 1 4 10 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 7698285868065 0 1 3 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 94560554518305 0 1 4 5 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 176219951211280 1 3 2 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_1 G b1_11))
                          · exact Or.inr (fast10 53504679165985 0 1 11 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 169476279927040 2 9 8 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10))
                  · exact Or.inr (fast10 57902724686080 2 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 176430079186960 1 4 5 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_1 G b1_11))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 111276562843425 0 1 9 8 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 186042254106880 2 3 9 8 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 53147949678625 0 1 11 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e38 G with r4_8|b4_8
      · rcases e58 G with r9_10|b9_10
        · rcases e26 G with r2_10|b2_10
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 225358186785 0 1 9 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 132164740253985 0 1 9 8 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e39 G with r4_9|b4_9
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 6620561279265 0 1 5 4 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 6805246970145 0 1 9 4 5 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 4605657745185 0 1 9 10 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 94783351556385 0 1 9 8 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 9042885887265 0 1 9 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · exact Or.inr (fast10 92868621402145 0 1 5 10 11 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 92361815779105 0 1 5 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 4644302522145 0 1 9 10 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                  · exact Or.inr (fast10 53213194043425 0 1 11 3 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 57177447884065 0 1 11 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 9042885887265 0 1 9 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
          · exact Or.inr (fast10 57521045266465 0 1 11 10 9 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 9042885887265 0 1 9 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
        · exact Or.inr (fast10 53148769533985 0 1 11 3 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_176 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (r7_8 : G.red 7 8) (r4_11 : G.red 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
  · rcases e28 G with r3_4|b3_4
    · exact Or.inl (fast9 111274013198625 0 1 9 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
    · rcases e5 G with r0_7|b0_7
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 113496662802465 0 1 9 5 4 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 74256233070705 0 7 10 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e55 G with r7_11|b7_11
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 129967062515745 0 1 9 8 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e18 G with r1_10|b1_10
                · rcases e53 G with r7_9|b7_9
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 111296570130465 0 1 9 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 132187287846945 0 1 9 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 129967053080865 0 1 9 8 7 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 94795296966945 0 1 9 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e19 G with r1_11|b1_11
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 3806750345505 0 1 10 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 5722876184865 0 1 9 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 148658851479585 0 1 9 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 57691695221025 0 1 11 10 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 298655053345 0 1 5 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 7921362569505 0 1 9 8 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 57177165747745 0 1 11 10 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e39 G with r4_9|b4_9
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 74111808506145 0 1 10 11 4 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 132240586727680 2 4 5 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                                · exact Or.inr (fast10 57829142176000 2 3 11 10 6 7 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4))
                              · exact Or.inr (fast10 130468308877345 0 1 5 4 6 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e24 G with r2_8|b2_8
                      · rcases e8 G with r0_10|b0_10
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 150858316972065 0 1 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 150858310378785 0 1 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 150865021715745 0 1 9 3 2 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 115674072809505 0 1 9 8 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 131965286495265 0 1 3 2 8 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 133266398380065 0 1 9 8 5 4 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) r7_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 76456703045665 0 1 3 11 10 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 113537605783585 0 1 8 9 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 169601114605345 0 1 5 9 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 113475586424865 0 1 9 8 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 95221692186880 2 5 4 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 74257132421745 0 2 10 11 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 169687298310400 2 5 4 8 9 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10))
                      · exact Or.inr (fast10 370502240545 0 1 6 7 9 8 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
                · rcases e49 G with r6_9|b6_9
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 113491625117985 0 1 9 6 7 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 148667407859745 0 1 9 6 7 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                      · exact Or.inr (fast10 74247109760545 0 1 10 11 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 132167155187745 0 1 9 8 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · exact Or.inr (fast10 74255817528865 0 1 10 11 3 2 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                    · exact Or.inr (fast10 74101198723105 0 1 10 11 8 9 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
            · rcases e8 G with r0_10|b0_10
              · rcases e38 G with r4_8|b4_8
                · rcases e18 G with r1_10|b1_10
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 150857780232225 0 1 9 8 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 150866430984225 0 1 9 6 7 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 129967062515745 0 1 9 8 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 113473036323105 0 1 9 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e32 G with r3_8|b3_8
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 131965286499105 0 1 2 3 8 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 111052698764065 0 1 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 132167149946145 0 1 9 8 2 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 148733009486080 2 4 5 9 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                              · exact Or.inr (fast10 123434770139425 0 1 8 9 6 7 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 113473036323105 0 1 9 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 74330155720960 2 3 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 129967062515745 0 1 9 8 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 73668733011745 0 1 10 11 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e58 G with r9_10|b9_10
                  · rcases e34 G with r3_10|b3_10
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 150857780232225 0 1 9 8 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 8131497199905 0 1 6 7 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 57692416792065 0 4 11 10 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                            · exact Or.inr (fast10 141100851623440 1 5 4 8 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e25 G with r2_9|b2_9
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 10330520454945 0 1 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 129985306186785 0 1 9 2 3 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_0 G r0_7))
                                · exact Or.inr (fast10 106132997297185 0 1 6 2 3 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 589571974945 0 1 5 7 6 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                          · exact Or.inr (fast10 73669585557025 0 1 10 11 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 74321567883520 2 3 10 11 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                  · exact Or.inr (fast10 130105458499840 2 3 4 8 9 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5))
              · exact Or.inr (fast10 169327059162145 0 1 5 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e18 G with r1_10|b1_10
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 113496662802465 0 1 9 5 4 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
          · rcases e16 G with r1_8|b1_8
            · rcases e12 G with r1_4|b1_4
              · rcases e58 G with r9_10|b9_10
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 75893951400225 0 1 4 11 10 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 75897977932065 0 1 4 11 10 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e13 G with r1_5|b1_5
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 113838112703025 0 2 1 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 436634927905 0 1 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 94805078310945 0 1 9 4 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 132240586596385 0 1 5 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 509645181985 0 1 5 2 3 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e13 G with r1_5|b1_5
                  · rcases e9 G with r0_11|b0_11
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 131980055687745 0 2 3 1 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · exact Or.inr (fast10 76281462403105 0 1 3 11 10 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 186367815865345 0 7 6 2 3 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 111328390838305 0 1 5 9 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e32 G with r3_8|b3_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 76104136165665 0 1 9 11 10 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 105899553421345 0 1 4 5 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 372206958625 0 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 290603955745 0 1 8 9 5 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_177 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (r7_8 : G.red 7 8) (b4_11 : G.blue 4 11) (r1_7 : G.red 1 7) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 92359788824865 0 1 7 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
  · rcases e20 G with r2_4|b2_4
    · exact Or.inl (fast9 111068667447585 0 1 7 8 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
    · rcases e39 G with r4_9|b4_9
      · exact Or.inl (fast9 92948199309345 0 1 7 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 129967061532705 0 1 9 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
        · rcases e53 G with r7_9|b7_9
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 130039538518305 0 1 7 9 8 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e18 G with r1_10|b1_10
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 132187288829985 0 1 9 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e34 G with r3_10|b3_10
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 113457013754145 0 1 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 113267688114465 0 1 7 8 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 8131497199905 0 1 6 7 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 113611280255265 0 1 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 106068572787745 0 1 6 2 3 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 113839276499200 2 3 4 7 6 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 4842726634065 0 2 3 10 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_1 G r1_10) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 158617611634465 0 1 8 9 4 5 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_0 G b0_6))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e59 G with r9_11|b9_11
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 94863748008225 0 1 7 9 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 132324777787425 0 1 6 7 9 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · exact Or.inr (fast10 186260691124480 2 6 7 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 111090461048865 0 1 6 7 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 74038955680000 2 3 10 11 9 8 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5))
                        · exact Or.inr (fast10 88248837367585 0 1 8 9 11 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 94863748008225 0 1 7 9 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 111296569147425 0 1 9 7 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 130330833605665 0 1 6 2 3 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                          · exact Or.inr (fast10 88248837367585 0 1 8 9 11 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e9 G with r0_11|b0_11
                          · rcases e50 G with r6_10|b6_10
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 148658860326945 0 1 9 8 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                              · exact Or.inr (fast10 443516553505 0 1 6 7 4 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_0 G b0_5))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e43 G with r5_7|b5_7
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 111276167530785 0 1 9 8 10 11 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 132240585744640 2 5 4 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                                · exact Or.inr (fast10 653965030945 0 1 6 7 5 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                              · exact Or.inr (fast10 113975602020385 0 1 6 5 4 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 186259901612065 0 1 6 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 169831647695905 0 1 6 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e5 G with r0_7|b0_7
                · rcases e31 G with r3_7|b3_7
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 111275891788065 0 1 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 73668732028705 0 1 10 11 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 73669017229345 0 1 10 11 3 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 73670123279905 0 1 10 11 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e16 G with r1_8|b1_8
            · rcases e32 G with r3_8|b3_8
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 92389853137185 0 1 7 10 11 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e26 G with r2_10|b2_10
                  · rcases e14 G with r1_6|b1_6
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10258646839905 0 2 3 8 9 1 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 169687299293185 0 4 5 8 9 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 370499291425 0 1 6 7 9 8 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 169687299662080 2 3 5 8 9 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10))
              · rcases e18 G with r1_10|b1_10
                · rcases e26 G with r2_10|b2_10
                  · rcases e14 G with r1_6|b1_6
                    · rcases e57 G with r8_11|b8_11
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 6087092762145 0 1 6 7 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 148473848550945 0 1 6 7 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 131964000536865 0 1 6 7 8 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 148474418967105 0 2 3 1 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                              · exact Or.inr (fast10 517100680225 0 1 3 2 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e8 G with r0_10|b0_10
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 131942526028065 0 1 6 7 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 4987899884145 0 2 3 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 74103127548160 2 3 10 11 8 9 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_6 (b6_2 G b2_6))
                          · exact Or.inr (fast10 169841881400065 0 4 2 3 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 158846765642785 0 1 3 2 6 7 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_0 G b0_4))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e34 G with r3_10|b3_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 113267688114465 0 1 7 8 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 370499291425 0 1 6 7 9 8 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_4 (b4_0 G b0_4))
                        · exact Or.inr (fast10 167496259366945 0 1 6 7 9 8 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169831647695905 0 1 6 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169614004199680 2 3 8 9 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                · exact Or.inr (fast10 74288019953185 0 1 10 11 3 2 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_0 G b0_4))
            · exact Or.inr (fast10 289215776545 0 1 8 9 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))

theorem b910_178 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (_b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (r7_8 : G.red 7 8) (b4_11 : G.blue 4 11) (r1_7 : G.red 1 7) (b5_11 : G.blue 5 11) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 8066821032225 0 1 7 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
  · rcases e59 G with r9_11|b9_11
    · exact Or.inl (fast9 113611280255265 0 1 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
    · rcases e2 G with r0_4|b0_4
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 5515552319265 0 1 7 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e10 G with r1_2|b1_2
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 4834136699505 0 2 3 10 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e16 G with r1_8|b1_8
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 111091594052385 0 1 2 3 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                · rcases e38 G with r4_8|b4_8
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 5537831338785 0 1 2 3 10 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 7714573224225 0 1 7 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 7719670286625 0 1 5 4 8 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 4914248504865 0 1 7 10 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 5533646537505 0 1 2 3 10 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_0 G r0_4))
                              · exact Or.inr (fast10 88549511948065 0 1 5 4 11 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                          · exact Or.inr (fast10 88613936457505 0 1 5 4 11 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 4831847199345 0 2 3 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 123579265222945 0 1 5 4 8 9 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 88248869807905 0 1 8 9 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 4834136699505 0 2 3 10 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e44 G with r5_8|b5_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 7714572241185 0 1 7 8 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 149052718465825 0 1 2 3 5 4 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_0 G b0_6))
              · exact Or.inr (fast10 88613940773665 0 1 2 3 11 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
      · rcases e16 G with r1_8|b1_8
        · rcases e19 G with r1_11|b1_11
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 92876788740705 0 2 3 10 11 1 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
            · rcases e44 G with r5_8|b5_8
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 4437515392545 0 1 7 10 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                · rcases e18 G with r1_10|b1_10
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 7719671269665 0 1 4 5 8 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 7921614227745 0 1 9 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 106071347909665 0 1 4 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 73670123279905 0 1 10 11 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 105916732176385 0 4 5 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 7921614227745 0 1 9 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 53073021667105 0 1 11 9 8 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 141025345173025 0 1 8 9 6 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))

theorem b910_179 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (_b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (r7_8 : G.red 7 8) (b4_11 : G.blue 4 11) (r1_7 : G.red 1 7) (b5_11 : G.blue 5 11) (b3_10 : G.blue 3 10) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e16 G with r1_8|b1_8
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 111276277631265 0 1 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 132393172227105 0 1 7 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e12 G with r1_4|b1_4
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 6004368705825 0 1 4 5 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 6005438253345 0 1 4 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · rcases e44 G with r5_8|b5_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 10258532689680 1 4 5 8 9 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_1 G r1_10))
                    · exact Or.inr (fast10 179222385018145 0 1 10 3 2 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 74039237812480 2 3 10 11 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
            · rcases e43 G with r5_7|b5_7
              · rcases e48 G with r6_8|b6_8
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 14300973345 0 1 8 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 92948192589345 0 1 7 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 507616004385 0 1 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10137850889505 0 1 9 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 76373913798945 0 1 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 169327060014625 0 1 4 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169876526417185 0 1 4 3 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 176574817326625 0 1 4 5 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 185818912360225 0 1 4 5 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e49 G with r6_9|b6_9
        · rcases e45 G with r5_9|b5_9
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 451784758305 0 1 7 2 3 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
            · exact Or.inr (fast10 185830456198945 0 1 8 4 5 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 176209746368545 0 1 8 9 5 4 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 176209716147745 0 1 8 9 6 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
  · rcases e9 G with r0_11|b0_11
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 167497013670465 0 2 3 1 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e38 G with r4_8|b4_8
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 167156637914145 0 1 7 2 3 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 167156643136545 0 1 7 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e48 G with r6_8|b6_8
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 167560431534705 0 2 7 6 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e53 G with r7_9|b7_9
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 167148122406945 0 1 7 6 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 167363070001185 0 1 9 7 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 167488426016865 0 5 4 8 9 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 73669840037665 0 1 10 11 4 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 167350984791585 0 1 9 8 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 169614005182480 1 3 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 92361819830305 0 1 3 10 11 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 167350991388705 0 1 9 8 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e7 G with r0_9|b0_9
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 167488426016865 0 5 4 8 9 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167569021469265 0 2 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 148794908434465 0 1 6 8 9 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 167632667948065 0 1 3 2 6 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                  · exact Or.inr (fast10 93084968169505 0 1 3 10 11 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e43 G with r5_7|b5_7
          · rcases e18 G with r1_10|b1_10
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 224687261985 0 1 9 8 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 167568958881825 0 1 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 167350984791585 0 1 9 8 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 167569021469265 0 2 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e7 G with r0_9|b0_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 167569226072145 0 4 5 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e26 G with r2_10|b2_10
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 8350226253345 0 1 7 5 4 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 165507370075425 0 1 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 132376059447585 0 1 7 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 148794907451425 0 1 6 8 9 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 76100109633825 0 1 9 11 10 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 148435237484065 0 1 3 7 6 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 141244354941985 0 1 6 2 3 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 130468272428065 0 1 6 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 169350619681825 0 1 6 2 3 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 167496007025265 0 2 7 6 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 92941633073185 0 1 3 10 11 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 105568842053665 0 1 8 4 5 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e5 G with r0_7|b0_7
              · rcases e7 G with r0_9|b0_9
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 224687261985 0 1 9 8 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 9042322194465 0 1 9 6 7 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 6834702289185 0 1 9 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 95138776876065 0 1 7 2 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 167569226072145 0 4 5 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 167569222808145 0 2 3 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 73669302445345 0 1 10 11 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 74109838446625 0 1 10 11 3 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 169768582128400 1 3 2 6 7 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 169694233830160 1 3 2 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 4024492901665 0 1 10 3 2 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 3670746284065 0 1 10 3 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 167569021469265 0 2 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e7 G with r0_9|b0_9
              · rcases e8 G with r0_10|b0_10
                · rcases e59 G with r9_11|b9_11
                  · rcases e26 G with r2_10|b2_10
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 151140704474145 0 1 7 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 6821750867745 0 1 9 8 7 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_0 G r0_4))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 165507370075425 0 1 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 6821759223585 0 1 9 8 7 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 59672279123745 0 1 11 9 8 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 61870731954465 0 1 11 9 8 7 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 150929621266465 0 1 3 9 8 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 3670494625825 0 1 10 3 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 130103327076385 0 1 3 8 9 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 186325114650640 1 6 7 5 4 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57764743218465 0 1 11 10 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 57176879683105 0 1 11 10 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 148730482941985 0 1 6 9 8 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 169550117413120 2 3 9 8 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_2 G b2_10))
                  · exact Or.inr (fast10 74039238795280 1 3 10 11 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 169326493053985 0 1 3 2 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 727551849505 0 1 3 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e16 G with r1_8|b1_8
      · rcases e13 G with r1_5|b1_5
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 8836630205985 0 1 5 4 3 2 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 148457158609185 0 1 5 4 8 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e48 G with r6_8|b6_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 76100495477025 0 1 9 11 10 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 6152124629025 0 1 5 4 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 23457990945 0 1 5 4 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 653714195025 0 2 7 6 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 234197682465 0 1 9 5 4 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186229840172065 0 1 6 2 3 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 113273323391265 0 1 5 4 8 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 32620556865 0 2 3 1 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 141463932785665 0 7 6 2 3 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 141463429461025 0 1 3 2 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 8132523985185 0 1 5 4 8 9 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 6628486689825 0 1 3 2 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 186397388653825 0 5 4 3 2 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186397391859745 0 1 3 4 5 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e14 G with r1_6|b1_6
              · rcases e58 G with r9_10|b9_10
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 113839232255265 0 1 6 7 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 76310881765665 0 1 6 11 10 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 8286686425665 0 2 3 1 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e7 G with r0_9|b0_9
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 5942090664225 0 1 5 4 10 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 130040922638625 0 1 6 9 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                                · exact Or.inr (fast10 176364335936545 0 1 3 2 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 106279057503265 0 1 3 2 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 176220771069985 0 1 3 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176364839261185 0 7 6 2 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e11 G with r1_3|b1_3
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 131981744550465 0 2 3 1 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · exact Or.inr (fast10 148870448554240 2 3 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                    · exact Or.inr (fast10 186397369971745 0 1 3 2 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186397873296385 0 7 6 2 3 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 176364302390305 0 1 6 2 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
        · rcases e49 G with r6_9|b6_9
          · rcases e57 G with r8_11|b8_11
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 76293769005345 0 1 8 11 10 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
              · exact Or.inr (fast10 186367308232225 0 1 5 4 6 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176510358287905 0 1 5 4 6 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
          · rcases e38 G with r4_8|b4_8
            · rcases e43 G with r5_7|b5_7
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 9021316991265 0 1 9 8 4 5 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                · exact Or.inr (fast10 186229869279265 0 1 5 4 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e24 G with r2_8|b2_8
                · rcases e57 G with r8_11|b8_11
                  · rcases e37 G with r4_7|b4_7
                    · rcases e26 G with r2_10|b2_10
                      · rcases e58 G with r9_10|b9_10
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 97264701802785 0 1 7 6 11 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 8285797504545 0 1 7 4 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 92593169893665 0 1 9 10 11 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · exact Or.inr (fast10 186324358561825 0 1 5 4 6 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186367308232225 0 1 5 4 6 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186229869279265 0 1 5 4 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818911377185 0 1 5 4 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176510358287905 0 1 5 4 6 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176364329408545 0 1 5 4 6 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176355773028385 0 1 5 4 8 9 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 176209750677025 0 1 8 9 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))

theorem b910_180 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (r7_8 : G.red 7 8) (b4_11 : G.blue 4 11) (r1_7 : G.red 1 7) (b5_11 : G.blue 5 11) (b3_10 : G.blue 3 10) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e13 G with r1_5|b1_5
    · rcases e9 G with r0_11|b0_11
      · exact Or.inl (fast9 167497017065505 0 1 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e14 G with r1_6|b1_6
        · rcases e58 G with r9_10|b9_10
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 148803440347425 0 1 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 434916264225 0 1 6 7 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 5949662625825 0 1 6 7 10 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 7100705048865 0 1 6 7 8 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 186324863975680 2 7 6 4 5 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e32 G with r3_8|b3_8
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 363200918145 0 2 3 8 9 4 5 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_0 G r0_7))
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 307243476240 1 5 4 9 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                · exact Or.inr (fast10 186367813641985 0 7 6 4 5 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 111341281419520 2 3 8 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
        · rcases e40 G with r4_10|b4_10
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 6078992746785 0 1 5 4 10 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 5529236965665 0 1 5 4 10 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 186260970833185 0 1 6 7 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 185818597057825 0 1 6 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e9 G with r0_11|b0_11
      · rcases e4 G with r0_6|b0_6
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 167487357714465 0 1 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e1 G with r0_3|b0_3
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 361590331425 0 1 7 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 167488423732065 0 3 2 8 9 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e33 G with r3_9|b3_9
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 111549695953185 0 1 7 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 149096087445760 2 7 6 4 5 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (fast10 130404389781760 2 7 6 4 5 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 92361245239585 0 1 5 10 11 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 94560587118625 0 1 5 4 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 185819163035425 0 1 5 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e16 G with r1_8|b1_8
    · rcases e32 G with r3_8|b3_8
      · rcases e14 G with r1_6|b1_6
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 111081863285025 0 1 6 7 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 74103914963200 2 3 10 11 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167488423735905 0 2 3 8 9 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 92802163706145 0 1 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 176541467698465 0 1 6 7 2 3 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_0 G b0_11))
      · rcases e27 G with r2_11|b2_11
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 57764458005105 0 2 11 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e7 G with r0_9|b0_9
            · rcases e8 G with r0_10|b0_10
              · rcases e44 G with r5_8|b5_8
                · rcases e2 G with r0_4|b0_4
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167488426999905 0 4 5 8 9 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 176428726899745 0 1 6 2 3 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 148435203941665 0 1 6 7 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 74112504766720 2 3 10 11 4 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_2 G b2_7))
              · exact Or.inr (fast10 169831647695905 0 1 6 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 130429626176545 0 1 6 2 3 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 186260438483200 2 7 6 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
    · rcases e5 G with r0_7|b0_7
      · rcases e9 G with r0_11|b0_11
        · rcases e4 G with r0_6|b0_6
          · rcases e8 G with r0_10|b0_10
            · rcases e19 G with r1_11|b1_11
              · rcases e1 G with r0_3|b0_3
                · rcases e14 G with r1_6|b1_6
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 6005488388385 0 1 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 167415509942865 0 2 8 9 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 111712694452480 2 7 6 3 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (fast10 111712140804880 1 6 2 3 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 290034395425 0 1 8 9 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 186032319661840 1 8 9 4 5 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 11283003185185 0 1 8 9 4 5 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 290353149985 0 1 8 9 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 176209747351585 0 1 8 9 4 5 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 290604808225 0 1 8 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_181 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (r7_8 : G.red 7 8) (b4_11 : G.blue 4 11) (b1_7 : G.blue 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e2 G with r0_4|b0_4
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 129967061532705 0 1 9 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
      · rcases e26 G with r2_10|b2_10
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 6821750867745 0 1 9 8 7 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_0 G r0_4))
          · rcases e57 G with r8_11|b8_11
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 94783226314785 0 1 9 8 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 6821759223585 0 1 9 8 7 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e32 G with r3_8|b3_8
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 10128942200865 0 1 9 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167148366358305 0 1 6 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 132166176475425 0 1 9 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 4634278716705 0 1 9 10 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 167359574725665 0 1 9 2 3 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e18 G with r1_10|b1_10
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 7919929677345 0 1 9 8 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 93086814511360 2 3 4 10 11 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_2 G b2_9))
                                      · exact Or.inr (fast10 589293774625 0 1 7 6 4 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 169694199297040 1 6 3 2 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 106279024940065 0 1 6 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e7 G with r0_9|b0_9
                              · rcases e10 G with r1_2|b1_2
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 167497013666625 0 3 2 1 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 111325611534625 0 1 6 9 10 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 113802294342160 1 2 3 4 5 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                              · exact Or.inr (fast10 151320345859105 0 1 6 2 3 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132602860487440 1 6 2 3 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 7919928694305 0 1 9 8 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 185818346382625 0 1 7 6 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 132174732855585 0 1 9 6 7 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e18 G with r1_10|b1_10
                          · rcases e1 G with r0_3|b0_3
                            · rcases e19 G with r1_11|b1_11
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 167350447925025 0 1 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 94783227297825 0 1 9 8 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 6821760206625 0 1 9 8 7 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 74111959171665 0 2 10 11 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 653813642785 0 1 7 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 141107739062305 0 1 7 6 9 8 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 176218809394960 1 7 6 9 8 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_1 G b1_11))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e50 G with r6_10|b6_10
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 167350447925025 0 1 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 7921371512865 0 1 9 8 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 113250578835745 0 1 7 6 4 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 113250641750305 0 1 7 5 4 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 113838918049825 0 1 7 5 4 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                          · exact Or.inr (fast10 169621739038480 1 7 6 9 8 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 176292109514785 0 1 7 6 9 8 3 2 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 726759999265 0 1 7 5 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e7 G with r0_9|b0_9
              · rcases e33 G with r3_9|b3_9
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 6805116241185 0 1 9 3 2 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 165134915880225 0 1 9 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 10330520451105 0 1 6 7 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 167359574721825 0 1 9 3 2 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e3 G with r0_5|b0_5
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 6805117224225 0 1 9 3 2 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 7994554724865 0 2 3 9 8 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 3751771395105 0 1 10 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 93022421459200 2 3 4 10 11 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                              · exact Or.inr (fast10 140768436639265 0 1 7 6 3 2 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 169359993825040 1 6 7 5 4 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_1 G b1_10))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 4891976754465 0 1 8 10 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 7994553741825 0 2 3 9 8 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 185818346382625 0 1 7 6 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 176511150744865 0 1 7 6 2 3 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · rcases e13 G with r1_5|b1_5
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167497016934465 0 4 5 1 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 176511150026785 0 1 7 6 4 5 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 70805373548560 1 5 4 11 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 141464210728225 0 1 7 6 2 3 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · rcases e32 G with r3_8|b3_8
          · rcases e9 G with r0_11|b0_11
            · rcases e3 G with r0_5|b0_5
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 6834702289185 0 1 9 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e38 G with r4_8|b4_8
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 10258646839905 0 2 3 8 9 1 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 167350991388705 0 1 9 8 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e1 G with r0_3|b0_3
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 4625688782625 0 1 9 10 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 129967052593185 0 1 9 8 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 4625689765665 0 1 9 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 92601474650145 0 1 9 10 11 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 76104136165665 0 1 9 11 10 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e7 G with r0_9|b0_9
                                        · rcases e16 G with r1_8|b1_8
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 6957856993905 0 2 3 8 9 10 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_1 G r1_10) r1_4 (r4_5 G) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 130294966535440 1 4 5 3 2 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                                          · exact Or.inr (fast10 149095532680720 1 6 4 5 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                        · exact Or.inr (fast10 167813018052385 0 1 6 4 5 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 167359574725665 0 1 9 2 3 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 169600263677200 1 7 6 9 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 131942525085985 0 1 6 7 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 167497013666625 0 3 2 1 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 131942525085985 0 1 6 7 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 113802293359120 1 2 3 5 4 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 167561438184225 0 1 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 169768585273600 2 3 5 6 7 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (fast10 70951405761040 1 2 3 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 148434953262625 0 1 7 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 185818344159265 0 1 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e7 G with r0_9|b0_9
            · rcases e45 G with r5_9|b5_9
              · rcases e9 G with r0_11|b0_11
                · rcases e1 G with r0_3|b0_3
                  · rcases e53 G with r7_9|b7_9
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 129971079125025 0 1 9 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 357562816545 0 1 8 7 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 357562812705 0 1 8 7 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 74150018875425 0 1 10 11 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 3733407701025 0 1 10 7 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 4893419569185 0 1 8 10 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 57682761941025 0 1 11 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 176218810378000 1 7 6 9 8 3 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_1 G b1_11))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 4893419569185 0 1 8 10 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 169621731174160 1 7 6 9 8 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 113293240080400 1 7 6 4 5 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_1 G b1_8))
                    · exact Or.inr (fast10 169614005182720 2 3 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                  · exact Or.inr (fast10 129743254496545 0 1 7 6 2 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                · exact Or.inr (fast10 185818344159265 0 1 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e37 G with r4_7|b4_7
                  · rcases e19 G with r1_11|b1_11
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 151067960737905 0 5 4 7 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 148434953262625 0 1 7 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 176429262787600 1 7 6 2 3 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_1 G b1_11))
                  · exact Or.inr (fast10 169614538973440 2 3 8 9 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_2 G b2_10))
                · exact Or.inr (fast10 176502562907425 0 1 7 6 2 3 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 130469093999905 0 1 7 6 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e46 G with r5_10|b5_10
      · rcases e59 G with r9_11|b9_11
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e24 G with r2_8|b2_8
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 76112726095905 0 1 9 11 10 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
              · rcases e26 G with r2_10|b2_10
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 132376311105825 0 1 6 7 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 9021316008225 0 1 9 8 5 4 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 6821758109985 0 1 9 8 7 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 76102531844385 0 1 9 11 10 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 76108800198945 0 1 9 11 10 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 149074024269345 0 1 4 5 8 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 150865026746145 0 1 9 4 5 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 111704382533665 0 1 7 6 10 11 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 113250647295265 0 1 7 3 2 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 93084876965665 0 1 6 10 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 167632624571425 0 1 6 2 3 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e49 G with r6_9|b6_9
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 9003668474145 0 1 9 6 7 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3751771395105 0 1 10 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 113496658298145 0 1 9 3 2 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 73669837219105 0 1 10 11 2 3 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                        · exact Or.inr (fast10 516312155425 0 1 7 3 2 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 516278609185 0 1 7 6 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 129743254619425 0 1 7 6 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e49 G with r6_9|b6_9
              · rcases e26 G with r2_10|b2_10
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 9042315470625 0 1 9 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 132367754725665 0 1 8 7 6 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 7929918949665 0 1 9 6 7 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 113293239093520 1 7 6 5 4 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_1 G b1_8))
                      · exact Or.inr (fast10 167633379542305 0 1 7 3 2 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                · exact Or.inr (fast10 129743254619425 0 1 7 6 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 370249729825 0 1 7 6 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
        · rcases e32 G with r3_8|b3_8
          · rcases e38 G with r4_8|b4_8
            · rcases e26 G with r2_10|b2_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 10128942200865 0 1 9 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 7919926348065 0 1 9 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 113594177585185 0 1 7 6 9 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 129743254619425 0 1 7 6 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 123734585926945 0 1 7 6 2 3 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
          · exact Or.inr (fast10 158910368081185 0 1 7 6 2 3 8 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_0 G b0_4))
      · exact Or.inr (fast10 167126647858465 0 1 7 6 2 3 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
  · exact Or.inr (fast10 169325670982945 0 1 7 6 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_182 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (b7_8 : G.blue 7 8) (r4_9 : G.red 4 9) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e21 G with r2_5|b2_5
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 5722515900705 0 1 9 8 10 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 9040911693345 0 1 9 4 5 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 132392371421985 0 1 2 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e3 G with r0_5|b0_5
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 5722516518945 0 1 9 8 10 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 8068250468865 0 2 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 76098239400225 0 1 9 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · exact Or.inr (fast10 111087618310945 0 1 2 3 10 11 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 111052983845665 0 1 2 3 10 11 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
    · rcases e28 G with r3_4|b3_4
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 92784178989345 0 1 8 10 11 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e9 G with r0_11|b0_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 167568149398305 0 1 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 75911808889360 1 2 3 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_1 G b1_8))
            · exact Or.inr (fast10 185831516042785 0 1 8 7 6 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e13 G with r1_5|b1_5
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 8068250468385 0 1 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
          · rcases e58 G with r9_10|b9_10
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 6942549641505 0 1 5 4 9 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e40 G with r4_10|b4_10
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 6970735364385 0 1 5 4 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 8065952024865 0 1 5 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 6004367722785 0 1 5 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 6981338529825 0 1 5 4 9 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 167568153575985 0 2 1 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 517984314145 0 1 2 5 4 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 76384284401920 2 5 4 11 10 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e45 G with r5_9|b5_9
                          · rcases e25 G with r2_9|b2_9
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 95108628678945 0 1 7 6 11 10 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 130313606138145 0 1 5 4 8 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                                · exact Or.inr (fast10 185835490477825 0 6 7 8 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 92948200292385 0 1 7 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 176283485566465 0 6 7 8 9 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186179087533825 0 6 7 8 9 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185818344293665 0 1 7 6 2 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e33 G with r3_9|b3_9
                  · rcases e19 G with r1_11|b1_11
                    · rcases e10 G with r1_2|b1_2
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 6981335139105 0 1 2 3 9 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167568153575985 0 2 1 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 113627658193185 0 1 5 4 9 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                              · exact Or.inr (fast10 185835491714305 0 6 7 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185818378945825 0 1 7 3 2 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 129744960324385 0 1 2 5 4 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 57177194989345 0 1 11 10 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 92876958818560 2 5 4 10 11 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
            · exact Or.inr (fast10 57545996181760 2 3 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
        · rcases e58 G with r9_10|b9_10
          · rcases e7 G with r0_9|b0_9
            · rcases e31 G with r3_7|b3_7
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 92567114909985 0 1 9 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e25 G with r2_9|b2_9
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 4627659524385 0 1 9 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 9316908160545 0 1 6 7 3 2 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 9042634232865 0 1 9 2 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 94847641880865 0 1 8 9 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 3780654945825 0 1 10 7 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 129756425128225 0 1 8 7 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 59671859726625 0 1 11 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 176366542865680 1 5 4 3 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_1 G b1_11))
              · rcases e33 G with r3_9|b3_9
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 6005488388385 0 1 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 148680499003425 0 1 9 4 5 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 3805346564385 0 1 10 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 109332693027105 0 1 10 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 148680493516065 0 1 9 3 2 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 148747608994305 0 2 3 9 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 148749296873985 0 2 3 9 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 57765822603520 2 3 11 10 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 148747608011265 0 2 3 9 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 298084636705 0 1 5 9 8 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 169343416567585 0 1 5 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 132175739503905 0 1 9 3 2 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · exact Or.inr (fast10 92395922482960 1 5 4 10 11 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                          · exact Or.inr (fast10 113252536701985 0 1 5 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e2 G with r0_4|b0_4
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 3780650633505 0 1 10 7 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 74148321069345 0 1 10 11 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e26 G with r2_10|b2_10
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 6843896186145 0 1 9 3 2 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 6833301964065 0 1 9 3 2 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 165134915880225 0 1 9 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                        · rcases e1 G with r0_3|b0_3
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 9178349528865 0 1 4 5 9 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 7973761078785 0 4 5 9 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 123182250157345 0 1 4 5 2 3 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 9178349528865 0 1 4 5 9 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                              · exact Or.inr (fast10 87988717725985 0 1 4 5 11 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 92386762991905 0 1 5 10 11 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 175962783503905 0 1 5 4 3 2 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 b8_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 129779317818640 1 5 4 3 2 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 6833301964065 0 1 9 3 2 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 3661610641185 0 1 10 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 60750315935265 0 1 11 9 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 176511117579280 1 6 7 2 3 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_1 G b1_11))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 167568149206065 0 4 1 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_1 G r1_4) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 517986403105 0 1 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 517986272545 0 1 4 3 2 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 129779317818640 1 5 4 3 2 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                                · exact Or.inr (fast10 175962783503905 0 1 5 4 3 2 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 b8_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 105575725299745 0 1 6 7 8 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169361133294625 0 1 5 2 3 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e8 G with r0_10|b0_10
                  · rcases e4 G with r0_6|b0_6
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 3661618348065 0 1 10 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 113458160074785 0 1 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 8068247073345 0 2 3 1 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 7922218194465 0 1 9 8 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 5723201667105 0 1 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 7986649301025 0 1 8 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 60750322532385 0 1 11 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 176138598499600 1 8 9 3 2 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_1 G b1_11))
                                        · exact Or.inr (fast10 298090903585 0 1 3 9 8 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 176219951214625 0 1 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 95947572905505 0 1 8 9 11 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_2 G r2_11) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 128868497229345 0 1 9 8 10 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 74330148996880 1 5 10 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                                      · exact Or.inr (fast10 185836096663585 0 1 3 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186042255089920 2 3 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 169549580673280 2 3 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e46 G with r5_10|b5_10
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 6833298508065 0 1 9 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 6843901673505 0 1 9 4 5 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 59953453992225 0 1 11 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · exact Or.inr (fast10 517983196705 0 1 5 4 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 78271490656545 0 1 9 11 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 186325682847760 1 5 4 6 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 92876959670305 0 1 5 10 11 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 88478913421345 0 1 5 4 11 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 169833009283105 0 1 5 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 728117957665 0 1 5 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 57545996181760 2 3 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
  · rcases e3 G with r0_5|b0_5
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 6005447995905 0 2 3 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
      · rcases e41 G with r4_11|b4_11
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 6005498314785 0 1 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
          · rcases e25 G with r2_9|b2_9
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 129948540490785 0 1 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e7 G with r0_9|b0_9
                · rcases e45 G with r5_9|b5_9
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 129949882647585 0 1 9 2 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 113458159091745 0 1 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 129949949755425 0 1 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 74322160932385 0 1 10 11 3 2 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 78436991434785 0 1 4 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 74185265139745 0 1 10 11 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 11293200390160 1 4 5 9 8 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_1 G b1_10))
                · exact Or.inr (fast10 4026654933025 0 1 10 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e13 G with r1_5|b1_5
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 97201824202785 0 1 5 4 11 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                · exact Or.inr (fast10 591150737185 0 1 6 4 5 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
              · exact Or.inr (fast10 169759708579600 1 5 6 7 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · rcases e7 G with r0_9|b0_9
          · rcases e5 G with r0_7|b0_7
            · rcases e16 G with r1_8|b1_8
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 6005498314785 0 1 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · rcases e33 G with r3_9|b3_9
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 132369013036065 0 1 8 2 3 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                    · exact Or.inr (fast10 169342817297680 1 6 7 8 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 169686414680080 1 6 7 8 9 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 169334260917520 1 8 7 6 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
            · exact Or.inr (fast10 73670121060385 0 1 10 11 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 74395393480225 0 1 10 11 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e37 G with r4_7|b4_7
      · rcases e45 G with r5_9|b5_9
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 148680498020385 0 1 9 5 4 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
          · exact Or.inr (fast10 73690492475425 0 1 10 11 8 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
        · exact Or.inr (fast10 74322104307745 0 1 10 11 3 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
      · exact Or.inr (fast10 73669555082785 0 1 10 11 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))

theorem b910_183 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (b7_8 : G.blue 7 8) (r4_9 : G.red 4 9) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · rcases e26 G with r2_10|b2_10
    · rcases e40 G with r4_10|b4_10
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 8068250468385 0 1 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 8065952024865 0 1 5 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e20 G with r2_4|b2_4
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 74255696331345 0 2 10 11 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e44 G with r5_8|b5_8
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 8065952028705 0 1 5 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (fast10 53074648932385 0 1 11 9 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 8065952028705 0 1 5 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (fast10 53073051887905 0 1 11 9 8 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 74038669615360 2 3 10 11 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
      · exact Or.inr (fast10 111568657588480 2 3 5 4 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
    · exact Or.inr (fast10 169906309177600 2 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
  · rcases e8 G with r0_10|b0_10
    · rcases e34 G with r3_10|b3_10
      · rcases e10 G with r1_2|b1_2
        · rcases e9 G with r0_11|b0_11
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 167568153576225 0 1 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 4987295913585 0 6 7 10 3 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 106071099200545 0 1 5 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 176576678348065 0 1 5 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 70740135719440 1 2 3 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
      · rcases e21 G with r2_5|b2_5
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 8068250468865 0 2 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
          · exact Or.inr (fast10 111568657334305 0 1 5 3 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 74038670598400 2 3 10 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
    · exact Or.inr (fast10 169906308923425 0 1 5 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_184 (r0_2 : G.red 0 2) (_b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) (b2_6 : G.blue 2 6) (b7_8 : G.blue 7 8) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e46 G with r5_10|b5_10
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 57763020800625 0 2 11 10 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e1 G with r0_3|b0_3
        · rcases e19 G with r1_11|b1_11
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e5 G with r0_7|b0_7
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 5720903227425 0 1 9 8 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · rcases e58 G with r9_10|b9_10
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 57764458005105 0 2 11 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 148659102550305 0 1 9 8 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 148657414670625 0 1 9 8 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 129949939832865 0 1 9 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 146460112849185 0 1 9 8 10 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 132164743091745 0 1 9 8 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 113455865087265 0 1 9 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 164052181481505 0 1 9 8 10 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                                              · rcases e26 G with r2_10|b2_10
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 129965715658785 0 1 9 8 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · rcases e40 G with r4_10|b4_10
                                                      · rcases e24 G with r2_8|b2_8
                                                        · exact Or.inl (fast9 113473045923105 0 1 9 8 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                        · rcases e11 G with r1_3|b1_3
                                                          · exact Or.inl (fast9 8065958556225 0 2 3 1 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                          · rcases e34 G with r3_10|b3_10
                                                            · rcases e45 G with r5_9|b5_9
                                                              · exact Or.inl (fast9 165132907149345 0 1 9 5 4 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                              · rcases e50 G with r6_10|b6_10
                                                                · rcases e37 G with r4_7|b4_7
                                                                  · exact Or.inl (fast9 5723201667105 0 1 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                                                  · rcases e43 G with r5_7|b5_7
                                                                    · exact Or.inl (fast9 5723202650145 0 1 9 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                                    · rcases e57 G with r8_11|b8_11
                                                                      · exact Or.inl (fast9 96980362163745 0 1 9 8 11 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                                                      · rcases e10 G with r1_2|b1_2
                                                                        · exact Or.inl (fast9 8065958552385 0 3 2 1 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                                        · exact Or.inr (fast10 106134104584720 1 2 3 7 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4))
                                                                · exact Or.inr (fast10 57756129828880 1 3 11 10 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4))
                                                            · rcases e47 G with r5_11|b5_11
                                                              · exact Or.inl (fast9 128866207729185 0 1 9 8 10 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                              · exact Or.inr (fast10 74185264472080 1 3 10 11 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                                                      · rcases e25 G with r2_9|b2_9
                                                        · exact Or.inl (fast9 60842515694625 0 1 11 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                        · exact Or.inr (fast10 74185258980880 1 4 10 11 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                                                    · rcases e13 G with r1_5|b1_5
                                                      · exact Or.inl (fast9 57608405320305 0 2 11 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                                                      · exact Or.inr (fast10 517983323425 0 1 5 3 2 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 169696174547200 2 3 5 4 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                                            · exact Or.inr (fast10 169696171279120 1 4 2 3 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                                        · rcases e18 G with r1_10|b1_10
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 76456323457905 0 3 2 11 10 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                                            · exact Or.inr (fast10 361693349665 0 1 7 8 9 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 73708199368225 0 1 10 11 3 2 6 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 176219941476385 0 1 4 9 8 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 728120906785 0 1 4 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 169343413618465 0 1 4 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 298091517985 0 1 4 9 8 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                  · exact Or.inr (fast10 57545995198720 2 3 11 10 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
              · rcases e25 G with r2_9|b2_9
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 129949939832865 0 1 9 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (fast10 591216727585 0 1 4 5 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 591183177505 0 1 4 5 6 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
          · rcases e2 G with r0_4|b0_4
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 78434701746945 0 3 2 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 176576678479120 1 4 5 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_1 G b1_11))
            · exact Or.inr (fast10 53431373546785 0 1 11 3 2 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · rcases e59 G with r9_11|b9_11
          · rcases e13 G with r1_5|b1_5
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 123733716260385 0 1 5 4 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · rcases e21 G with r2_5|b2_5
                · rcases e25 G with r2_9|b2_9
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 7178235939105 0 1 5 4 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 6087099025185 0 1 6 7 10 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 146741856045345 0 1 5 4 10 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · exact Or.inr (fast10 167560683692065 0 1 6 7 8 9 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 581519517985 0 1 4 5 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 298089425185 0 1 4 9 8 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 371383904545 0 1 5 4 9 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 158911193915425 0 1 4 5 6 7 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_0 G b0_3))
    · exact Or.inr (fast10 57692590055680 2 3 11 10 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
  · rcases e46 G with r5_10|b5_10
    · rcases e12 G with r1_4|b1_4
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 4986462679665 0 2 3 10 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_0 G r0_8))
        · exact Or.inr (fast10 186179088974080 2 6 7 8 9 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e8 G with r0_10|b0_10
        · rcases e18 G with r1_10|b1_10
          · rcases e9 G with r0_11|b0_11
            · rcases e59 G with r9_11|b9_11
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e34 G with r3_10|b3_10
                  · rcases e3 G with r0_5|b0_5
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 5720906426145 0 1 9 8 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 5722886111265 0 1 9 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 5722876184865 0 1 9 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 7919926348065 0 1 9 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 7921614227745 0 1 9 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 59669990111265 0 1 11 9 8 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 60769502257185 0 1 11 9 8 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 78273178536225 0 1 9 11 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e7 G with r0_9|b0_9
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 7919925365025 0 1 9 8 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 5723202650145 0 1 9 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                      · rcases e23 G with r2_7|b2_7
                                                        · exact Or.inl (fast9 5723194943265 0 1 9 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                        · rcases e26 G with r2_10|b2_10
                                                          · rcases e1 G with r0_3|b0_3
                                                            · rcases e24 G with r2_8|b2_8
                                                              · exact Or.inl (fast9 7919929681185 0 1 9 8 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                              · rcases e41 G with r4_11|b4_11
                                                                · exact Or.inl (fast9 78271490660385 0 1 9 11 4 5 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                                                · rcases e15 G with r1_7|b1_7
                                                                  · exact Or.inl (fast9 4988151542385 0 2 3 10 6 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · rcases e13 G with r1_5|b1_5
                                                                      · exact Or.inl (fast9 4986463662705 0 2 3 10 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 141036678772240 1 5 4 9 8 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                                                                    · exact Or.inr (fast10 653715465505 0 1 7 6 2 3 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                                            · exact Or.inr (fast10 140760695679265 0 1 4 5 8 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                                          · exact Or.inr (fast10 169623163183360 2 3 4 9 8 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                                                    · exact Or.inr (fast10 298942957345 0 1 4 9 8 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 728120906785 0 1 4 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 60748023105825 0 1 11 9 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 518237934625 0 1 4 2 3 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                    · rcases e7 G with r0_9|b0_9
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 5723194943265 0 1 9 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e13 G with r1_5|b1_5
                                            · exact Or.inl (fast9 4986463662705 0 2 3 10 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                            · exact Or.inr (fast10 176219943573520 1 5 4 9 8 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_1 G b1_11))
                                        · exact Or.inr (fast10 53294538314785 0 1 11 2 3 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 728120906785 0 1 4 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 186325684199680 2 3 5 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 186398984577280 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 186188848963840 2 3 5 4 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 298091517985 0 1 4 9 8 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                  · exact Or.inr (fast10 186179088974080 2 6 7 8 9 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e11 G with r1_3|b1_3
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 8068247073345 0 2 3 1 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 106071100444705 0 1 4 5 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 70740134732560 1 3 2 11 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
            · exact Or.inr (fast10 176219941476385 0 1 4 9 8 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 169549571983120 1 4 9 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 169622871672865 0 1 4 9 8 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 186252389720320 2 3 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_185 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (b0_8 : G.blue 0 8) (r1_11 : G.red 1 11) (r7_9 : G.red 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · exact Or.inl (fast9 57610409609505 0 1 11 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
  · rcases e39 G with r4_9|b4_9
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 57588272531745 0 1 11 10 7 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
      · rcases e15 G with r1_7|b1_7
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 4832644008225 0 1 7 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 94863748008225 0 1 7 9 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 167568740778000 1 7 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e55 G with r7_11|b7_11
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 111275891788065 0 1 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 76373923725345 0 1 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 130314475145505 0 1 7 6 8 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e40 G with r4_10|b4_10
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 7177700182305 0 1 7 5 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 130041023496225 0 1 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 130313607121185 0 1 4 5 8 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 95109639244065 0 1 4 5 11 10 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 92841623914785 0 1 4 10 11 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 59954606115105 0 1 11 7 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 95108880337185 0 1 6 7 11 10 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 93020458354465 0 1 6 10 11 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 132602889725185 0 5 4 6 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 76348144388385 0 1 7 11 10 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 663409100065 0 1 4 5 2 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 95138944649505 0 1 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 76373913798945 0 1 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 130403851927585 0 1 6 5 4 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 9457575089185 0 1 6 2 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 73710387615265 0 1 10 11 3 2 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 (b8_0 G b0_8))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 130041025593360 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                            · exact Or.inr (fast10 662556792865 0 1 6 7 3 4 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 663156447265 0 1 5 4 3 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e8 G with r0_10|b0_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 10275293233185 0 1 5 4 9 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 8068250468385 0 1 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 4833720437025 0 1 5 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 8041792833825 0 1 5 4 9 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 111274021683825 0 2 9 8 10 11 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 111778539454720 2 5 4 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                                    · exact Or.inr (fast10 129787623527425 0 4 5 2 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 10411006374465 0 2 3 1 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 129787625485345 0 1 3 2 5 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 73710387615265 0 1 10 11 3 2 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 169335651185665 0 8 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e33 G with r3_9|b3_9
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 57657083857185 0 1 11 10 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 106216557663265 0 1 5 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 123808425213985 0 1 5 4 6 7 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 132604517942305 0 1 5 2 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · rcases e13 G with r1_5|b1_5
              · rcases e5 G with r0_7|b0_7
                · rcases e14 G with r1_6|b1_6
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 8041792833825 0 1 5 4 9 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 6005498314785 0 1 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 149095564141825 0 5 4 6 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 74038670598400 2 3 10 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                  · exact Or.inr (fast10 141398969185825 0 1 6 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 141399506056705 0 7 6 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 141399000643105 0 1 5 4 6 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
        · rcases e33 G with r3_9|b3_9
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 57655646652705 0 1 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 57677116246305 0 1 11 10 8 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 113293528748065 0 1 7 6 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e46 G with r5_10|b5_10
      · rcases e15 G with r1_7|b1_7
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 5704797096225 0 1 9 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 6894235683105 0 1 7 9 8 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e14 G with r1_6|b1_6
              · rcases e55 G with r7_11|b7_11
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 94589188868385 0 1 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 148659830587425 0 1 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 6005488388385 0 1 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 8067081633825 0 1 6 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e43 G with r5_7|b5_7
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 8067072690465 0 1 6 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 146460807462945 0 1 9 8 10 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 76375306275105 0 1 6 11 10 8 9 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 111276554453025 0 1 9 8 10 11 6 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) r5_7 (r7_0 G r0_7))
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 113903693594640 1 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 663123887905 0 1 4 5 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 3960068392225 0 1 10 3 2 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 62016442075425 0 1 11 6 7 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 169832440234240 2 6 7 5 4 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_2 G b2_10))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 8067072690465 0 1 6 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 8067081046305 0 1 6 7 9 8 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 59672404426785 0 1 11 9 8 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_0 G r0_7))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 111275891788065 0 1 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 141400644670465 0 4 5 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 148805852869185 0 2 3 1 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 93022381944865 0 1 3 10 11 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 74328822011425 0 1 10 11 3 2 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e50 G with r6_10|b6_10
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 167422966759440 1 6 7 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 6005488388385 0 1 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 165223944618000 1 6 7 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_1 G r1_11))
                              · exact Or.inr (fast10 113911710372865 0 7 6 2 3 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 93020989449985 0 7 6 10 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 106215136318465 0 7 6 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e8 G with r0_10|b0_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 57618328488225 0 1 11 10 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e9 G with r0_11|b0_11
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 167569558340145 0 2 1 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 88624083780385 0 1 2 3 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 176139164477185 0 8 9 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 74328822011425 0 1 10 11 3 2 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169541804254465 0 8 9 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e43 G with r5_7|b5_7
                · rcases e50 G with r6_10|b6_10
                  · rcases e47 G with r5_11|b5_11
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 130039539105825 0 1 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 111276167530785 0 1 9 8 10 11 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                        · exact Or.inr (fast10 662556927265 0 1 6 7 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 106214599447585 0 1 6 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 93020452579105 0 1 6 10 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 662554830625 0 1 6 7 5 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 662305269025 0 1 7 6 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e14 G with r1_6|b1_6
        · rcases e5 G with r0_7|b0_7
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 57618328488225 0 1 11 10 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 95140236505665 0 2 3 1 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                · exact Or.inr (fast10 95219432829985 0 1 3 2 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 95220020035585 0 7 6 3 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 95219483164705 0 1 6 3 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
end WildCycles.Offset
