import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_186 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (b0_8 : G.blue 0 8) (r1_11 : G.red 1 11) (b7_9 : G.blue 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e20 G with r2_4|b2_4
    · rcases e10 G with r1_2|b1_2
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 57176055351585 0 1 11 10 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
        · rcases e8 G with r0_10|b0_10
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 6804645349665 0 1 9 6 7 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 6152125612560 1 2 4 5 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e12 G with r1_4|b1_4
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 10118951818785 0 1 9 8 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 6004368705825 0 1 4 5 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 111274020571425 0 1 9 8 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e11 G with r1_3|b1_3
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 7698886505505 0 1 3 2 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 8065957573185 0 2 3 1 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 8350261904400 1 6 7 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 71032185705985 0 4 5 11 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 71032437368065 0 4 5 11 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 141107989737505 0 1 6 7 9 8 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 71032439713825 0 1 3 11 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 74328845013025 0 1 10 11 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e23 G with r2_7|b2_7
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 111276277631265 0 1 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · exact Or.inr (fast10 106216810565665 0 1 4 5 3 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 663442642465 0 1 4 5 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 169540704436225 0 8 9 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e13 G with r1_5|b1_5
      · rcases e8 G with r0_10|b0_10
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e10 G with r1_2|b1_2
            · rcases e31 G with r3_7|b3_7
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 10412443583265 0 1 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 57176589633825 0 1 11 10 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 167157275050785 0 1 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 167127117349665 0 1 2 3 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 92360959625505 0 1 5 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 111051758121585 0 2 3 7 10 11 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_1 G r1_11) r1_4 (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 106216808469505 0 5 4 2 3 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 663696397345 0 1 4 2 3 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 73710388598305 0 1 10 11 3 2 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 b6_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 176137773225985 0 8 9 7 6 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 167568153575985 0 2 1 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 6005488388385 0 1 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 167486552027745 0 2 3 8 9 1 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 167127184441905 0 2 1 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 167127750541905 0 2 5 4 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 167422127899185 0 2 1 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 7698886505025 0 2 3 1 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 111566074874145 0 1 4 5 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 78436994514960 1 4 5 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                            · rcases e50 G with r6_10|b6_10
                                              · rcases e34 G with r3_10|b3_10
                                                · rcases e52 G with r7_8|b7_8
                                                  · exact Or.inl (fast9 164408663753505 0 1 2 3 10 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · rcases e48 G with r6_8|b6_8
                                                      · exact Or.inl (fast9 164407153804065 0 1 2 3 10 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                      · rcases e26 G with r2_10|b2_10
                                                        · rcases e44 G with r5_8|b5_8
                                                          · exact Or.inl (fast9 164407059432225 0 1 2 3 10 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                          · rcases e16 G with r1_8|b1_8
                                                            · rcases e15 G with r1_7|b1_7
                                                              · rcases e40 G with r4_10|b4_10
                                                                · rcases e42 G with r5_6|b5_6
                                                                  · exact Or.inl (fast9 7698280319265 0 1 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                                  · rcases e43 G with r5_7|b5_7
                                                                    · exact Or.inl (fast9 7698028661025 0 1 4 5 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                                    · rcases e23 G with r2_7|b2_7
                                                                      · exact Or.inl (fast9 165507722380065 0 1 2 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                      · exact Or.inr (fast10 106215387976705 0 6 7 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 76529995751680 2 3 5 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                                                              · exact Or.inr (fast10 589390365985 0 1 7 3 2 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 565231178785 0 1 8 2 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                        · exact Or.inr (fast10 111712140801025 0 6 3 2 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 132602860483585 0 6 3 2 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 111712946110465 0 6 7 3 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 74328745465345 0 6 10 11 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 141399757714945 0 6 7 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 663695537185 0 1 3 2 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 164950235676705 0 1 5 4 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 115450990363425 0 1 2 5 4 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 167157529838625 0 1 5 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 6895438924065 0 1 5 9 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 5722632882465 0 1 9 8 10 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 663696397345 0 1 4 2 3 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 663694300705 0 1 4 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 106216806372385 0 1 4 2 3 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 663694304545 0 1 4 5 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74330969362465 0 1 10 11 3 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e43 G with r5_7|b5_7
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 5722884540705 0 1 9 8 10 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_0 G r0_2))
                          · exact Or.inr (fast10 93020452579105 0 1 6 10 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 663630529825 0 1 6 3 2 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 663628314145 0 1 6 4 5 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e42 G with r5_6|b5_6
                  · rcases e34 G with r3_10|b3_10
                    · rcases e40 G with r4_10|b4_10
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 7723763665185 0 1 5 6 7 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 7904438552865 0 1 9 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 7697459480865 0 1 7 6 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 662306248225 0 1 7 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 186033371637505 0 8 9 7 6 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186033371514625 0 8 9 7 6 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176137773225985 0 8 9 7 6 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 169540697097985 0 8 9 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 663693444385 0 1 5 3 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e20 G with r2_4|b2_4
    · rcases e13 G with r1_5|b1_5
      · rcases e24 G with r2_8|b2_8
        · rcases e2 G with r0_4|b0_4
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 5722625083425 0 1 9 8 10 7 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167568153444945 0 2 4 5 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 186033379505665 0 8 9 7 6 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 93022669922305 0 4 5 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 57838300176640 2 3 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
      · exact Or.inr (fast10 93022669791265 0 1 5 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e13 G with r1_5|b1_5
      · rcases e2 G with r0_4|b0_4
        · rcases e24 G with r2_8|b2_8
          · rcases e57 G with r8_11|b8_11
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 129778144250145 0 1 5 6 7 10 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e11 G with r1_3|b1_3
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150663161075265 0 4 5 1 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 11211032258305 0 8 9 7 6 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 663696520225 0 1 3 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 92868085162240 2 3 5 10 11 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
          · exact Or.inr (fast10 57838300176640 2 3 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
        · exact Or.inr (fast10 93022669922305 0 4 5 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 663693444385 0 1 5 3 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_187 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (r7_10 : G.red 7 10) (b3_6 : G.blue 3 6) (b0_8 : G.blue 0 8) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e46 G with r5_10|b5_10
    · rcases e39 G with r4_9|b4_9
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 6805246970145 0 1 9 4 5 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e52 G with r7_8|b7_8
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 5704797096225 0 1 9 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e49 G with r6_9|b6_9
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 148667407272225 0 1 9 6 7 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e15 G with r1_7|b1_7
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 8066821032225 0 1 7 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167470244954145 0 1 7 6 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 370247469345 0 1 7 6 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e5 G with r0_7|b0_7
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 95138692991265 0 1 7 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 374540896545 0 1 7 6 9 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e13 G with r1_5|b1_5
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 95109638261025 0 1 5 4 11 10 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 499662227745 0 1 5 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e55 G with r7_11|b7_11
                                            · exact Or.inl (fast9 148805856264225 0 1 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 53439141152545 0 1 11 7 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 499027183905 0 1 7 8 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 113911126066465 0 1 5 4 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 53438092629025 0 1 11 2 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 57177446766625 0 1 11 10 3 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 57836036380705 0 1 11 10 3 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 57217681741345 0 1 11 10 3 2 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e8 G with r0_10|b0_10
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 6805112785185 0 1 9 4 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e45 G with r5_9|b5_9
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 10330529267745 0 1 6 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 10331665661985 0 1 4 5 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 233345386785 0 1 9 6 7 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 150938042315265 0 2 3 9 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 662305146145 0 1 7 6 2 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 132602824709665 0 1 4 5 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 662339798305 0 1 7 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 52821245842465 0 1 11 2 3 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 169325669742625 0 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 158373503137825 0 1 7 6 4 5 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_0 G b0_8))
              · rcases e34 G with r3_10|b3_10
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 7904355977505 0 1 9 4 5 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 53440002998305 0 1 11 3 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 57836170596385 0 1 11 10 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e34 G with r3_10|b3_10
            · rcases e21 G with r2_5|b2_5
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 111257915427105 0 1 9 7 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                · exact Or.inr (fast10 52822063474465 0 1 11 4 5 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 52822064710945 0 1 11 3 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 57220111224865 0 1 11 10 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
      · rcases e23 G with r2_7|b2_7
        · rcases e55 G with r7_11|b7_11
          · rcases e50 G with r6_10|b6_10
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 5704797096225 0 1 9 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e43 G with r5_7|b5_7
                · rcases e26 G with r2_10|b2_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 5722784466465 0 1 9 8 10 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 9239821224225 0 1 4 5 7 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 6804393691425 0 1 9 7 6 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 7921370925345 0 1 9 8 7 6 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 7921268197665 0 1 9 8 7 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 57836037494305 0 1 11 10 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 146460364507425 0 1 9 8 10 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (fast10 52822064714785 0 1 11 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 57836037498145 0 1 11 10 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 53439685476385 0 1 11 3 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 57836121382945 0 1 11 10 6 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 53439148613665 0 1 11 7 6 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 53439711692065 0 1 11 3 2 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e20 G with r2_4|b2_4
      · rcases e33 G with r3_9|b3_9
        · rcases e52 G with r7_8|b7_8
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 111257914444065 0 1 9 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e49 G with r6_9|b6_9
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 129949940320545 0 1 9 6 7 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e15 G with r1_7|b1_7
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 361691089185 0 1 7 8 9 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167431515428385 0 1 7 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 344479786785 0 1 7 6 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 95138692991265 0 1 7 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 113628527200545 0 1 7 6 9 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 148710642170145 0 1 3 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 482482620705 0 1 5 4 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 141399000639265 0 1 5 4 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 141400073266945 0 5 4 7 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 149095568453665 0 1 3 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 53438089295905 0 1 11 4 5 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 57217677429025 0 1 11 10 5 4 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e59 G with r9_11|b9_11
                      · rcases e24 G with r2_8|b2_8
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 224789006625 0 1 9 8 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 6834702289185 0 1 9 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 148477898493985 0 1 7 6 4 5 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 123189131053345 0 1 7 6 4 5 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 141399792504865 0 1 7 6 3 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 106215422513185 0 1 7 6 3 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e18 G with r1_10|b1_10
                · rcases e37 G with r4_7|b4_7
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 5722515900705 0 1 9 8 10 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · exact Or.inr (fast10 53438124082465 0 1 11 3 2 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 53440002015265 0 1 11 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 74328845013025 0 1 10 11 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e27 G with r2_11|b2_11
            · rcases e12 G with r1_4|b1_4
              · rcases e7 G with r0_9|b0_9
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 482735261985 0 1 4 5 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 113870324827425 0 1 4 5 2 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 52822064710945 0 1 11 3 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 53504678182945 0 1 11 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 111096178634785 0 1 4 5 10 11 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 52822064714785 0 1 11 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
        · exact Or.inr (fast10 57836152717345 0 1 11 10 5 4 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_3 G b3_6) b3_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e33 G with r3_9|b3_9
        · rcases e48 G with r6_8|b6_8
          · rcases e5 G with r0_7|b0_7
            · rcases e39 G with r4_9|b4_9
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 148667155613985 0 1 9 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e15 G with r1_7|b1_7
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 7100453390625 0 1 7 6 8 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 62234083869985 0 1 11 3 2 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 94865492816385 0 2 3 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 149096373440545 0 1 7 6 3 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 57836035401505 0 1 11 10 5 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 57177445787425 0 1 11 10 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 57217710982945 0 1 11 10 5 4 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_8 (b8_0 G b0_8))
        · exact Or.inr (fast10 57836035278625 0 1 11 10 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
  · exact Or.inr (fast10 53440253673505 0 1 11 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_188 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (r0_11 : G.red 0 11) (r2_8 : G.red 2 8) (r2_9 : G.red 2 9) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · exact Or.inl (fast9 167331933606945 0 1 9 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e13 G with r1_5|b1_5
    · exact Or.inl (fast9 167155835622945 0 1 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 158553021572385 0 1 9 8 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
      · rcases e10 G with r1_2|b1_2
        · rcases e6 G with r0_8|b0_8
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 167568154571265 0 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 132186208883745 0 1 9 2 3 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e4 G with r0_6|b0_6
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 208464663585 0 1 9 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 223498167585 0 1 9 8 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 225637262625 0 1 9 8 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 130041023300385 0 1 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 167157275050785 0 1 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 167349106205985 0 1 9 8 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 167363433464865 0 1 9 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 167361991037985 0 1 9 2 3 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 57684254859520 2 3 11 10 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_2 G b2_7))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 167568987915345 0 6 7 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 167568149398305 0 1 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 92877211705600 2 3 5 10 11 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 238522094625 0 1 9 2 3 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 132240335315200 2 3 5 9 8 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                          · exact Or.inr (fast10 57682929721600 2 3 11 10 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6))
                · rcases e52 G with r7_8|b7_8
                  · rcases e23 G with r2_7|b2_7
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167423848219425 0 1 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 167361991037985 0 1 9 2 3 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 132240335306785 0 1 5 9 8 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 167568149267745 0 1 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 111053262518305 0 1 4 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 167568149267745 0 1 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 76384288571425 0 1 4 11 10 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · rcases e49 G with r6_9|b6_9
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 167568149398305 0 1 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 76529459003425 0 1 5 11 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 95221441380385 0 1 5 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e5 G with r0_7|b0_7
          · rcases e49 G with r6_9|b6_9
            · rcases e2 G with r0_4|b0_4
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 207574501665 0 1 9 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 113491625117985 0 1 9 6 7 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e8 G with r0_10|b0_10
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 208716321825 0 1 9 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 150856431789345 0 1 9 8 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 10137850893345 0 1 9 2 3 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 227710367265 0 1 9 6 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 150634546807585 0 1 2 3 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169327061254945 0 1 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 167431297324545 0 7 6 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 167424110375440 1 2 3 9 8 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_1 G b1_5))
              · exact Or.inr (fast10 113252002054945 0 1 2 3 5 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 167361991037985 0 1 9 2 3 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e55 G with r7_11|b7_11
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 129972303823905 0 1 9 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 88613939790625 0 1 2 3 11 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                · exact Or.inr (fast10 70885594182160 1 2 3 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
          · exact Or.inr (fast10 94560843219745 0 1 2 3 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_189 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (r0_11 : G.red 0 11) (r2_8 : G.red 2 8) (r2_9 : G.red 2 9) (b3_4 : G.blue 3 4) (r1_7 : G.red 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · exact Or.inl (fast9 167156704630305 0 1 7 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e31 G with r3_7|b3_7
    · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e22 G with r2_6|b2_6
      · exact Or.inl (fast9 167569021469985 0 1 7 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e45 G with r5_9|b5_9
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 167499433969185 0 1 4 5 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 167500301993505 0 1 7 6 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e47 G with r5_11|b5_11
              · rcases e6 G with r0_8|b0_8
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 164334919483425 0 1 7 6 10 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 132186215089185 0 1 9 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e8 G with r0_10|b0_10
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 88477205006625 0 1 7 6 11 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 167569026711585 0 1 7 6 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 150860734006305 0 1 9 2 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 92852904302625 0 1 8 10 11 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 167488524623905 0 1 4 8 9 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 94794227419425 0 1 9 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 11504472773665 0 1 4 2 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 95221438366480 1 4 2 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 95221438431265 0 1 4 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e6 G with r0_8|b0_8
                · rcases e38 G with r4_8|b4_8
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 167430715745025 0 3 2 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 94560017688865 0 1 4 5 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 93012791599360 2 3 7 10 11 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                · exact Or.inr (fast10 95221438431265 0 1 4 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e57 G with r8_11|b8_11
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 111631367407905 0 1 7 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e52 G with r7_8|b7_8
              · rcases e18 G with r1_10|b1_10
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 167500301993505 0 1 7 6 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 229370299425 0 1 9 2 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 74101079738145 0 1 10 11 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 167423730787185 0 3 2 9 8 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 129970014323745 0 1 9 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e6 G with r0_8|b0_8
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 167486544901665 0 1 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 111630499383585 0 1 4 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 167349111358065 0 2 9 8 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e19 G with r1_11|b1_11
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 167349112341105 0 2 9 8 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                              · exact Or.inr (fast10 167488527573025 0 1 5 8 9 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 57681550289185 0 1 11 10 5 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 132304762773760 2 3 4 8 9 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                                  · exact Or.inr (fast10 167127751566625 0 1 4 5 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                · exact Or.inr (fast10 95221442421505 0 3 2 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 167413653348385 0 1 8 9 5 4 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 111083037667905 0 2 3 1 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 167633915753025 0 2 3 1 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 167157526704705 0 2 3 1 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 113799513920545 0 1 6 2 3 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 132231747100705 0 1 8 9 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 76417796288545 0 1 3 11 10 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · rcases e6 G with r0_8|b0_8
                  · rcases e2 G with r0_4|b0_4
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 229370299425 0 1 9 2 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 95207412467745 0 1 7 6 11 10 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_9 (r9_0 G r0_9))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 167487350011425 0 1 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 123377239544865 0 1 9 2 3 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e48 G with r6_8|b6_8
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 233816282145 0 1 9 2 3 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 22356256545 0 1 7 6 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 158901777491745 0 1 7 6 8 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_11 (r11_0 G r0_11))
                                              · rcases e38 G with r4_8|b4_8
                                                · rcases e4 G with r0_6|b0_6
                                                  · rcases e44 G with r5_8|b5_8
                                                    · rcases e1 G with r0_3|b0_3
                                                      · rcases e26 G with r2_10|b2_10
                                                        · exact Or.inl (fast9 167148114700065 0 1 7 6 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e13 G with r1_5|b1_5
                                                          · exact Or.inl (fast9 19484979825 0 2 3 8 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                                                          · rcases e8 G with r0_10|b0_10
                                                            · rcases e55 G with r7_11|b7_11
                                                              · exact Or.inl (fast9 76511352748065 0 1 7 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                                              · rcases e3 G with r0_5|b0_5
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 150655440283425 0 1 7 6 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                                  · rcases e40 G with r4_10|b4_10
                                                                    · exact Or.inl (fast9 167148121423905 0 1 7 6 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                                    · rcases e41 G with r4_11|b4_11
                                                                      · exact Or.inl (fast9 150655447007265 0 1 7 6 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                                      · rcases e11 G with r1_3|b1_3
                                                                        · exact Or.inl (fast9 31517585985 0 2 3 1 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                                        · rcases e53 G with r7_9|b7_9
                                                                          · exact Or.inl (fast9 305757971745 0 1 7 9 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                                          · exact Or.inr (fast10 169876530733840 1 3 2 5 4 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_1 G b1_10))
                                                                · exact Or.inr (fast10 108853675512865 0 1 10 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                            · rcases e12 G with r1_4|b1_4
                                                              · exact Or.inl (fast9 19483996785 0 2 3 8 5 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
                                                              · exact Or.inr (fast10 169326810449185 0 1 4 3 2 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 74011017455905 0 1 10 11 9 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                    · exact Or.inr (fast10 132377775120640 2 3 4 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                                                  · exact Or.inr (fast10 74013466461985 0 1 10 11 9 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 132304762773760 2 3 4 8 9 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                                          · exact Or.inr (fast10 73670090839585 0 1 10 11 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e3 G with r0_5|b0_5
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 509224375425 0 5 4 2 3 8 9 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_0 G r0_7))
                                            · exact Or.inr (fast10 3816772943905 0 1 10 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 74320242038305 0 1 10 11 3 2 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 92939713388800 2 3 7 10 11 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 111699218860065 0 1 4 5 10 11 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) r2_9 (r9_0 G r0_9))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 95206544443425 0 1 4 5 11 10 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_9 (r9_0 G r0_9))
                                        · rcases e20 G with r2_4|b2_4
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 436092470385 0 5 4 2 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 3952538056225 0 1 10 7 6 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 113539764855040 2 3 8 9 5 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                                    · exact Or.inr (fast10 11294022461200 1 4 5 9 8 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_1 G b1_10))
                                  · exact Or.inr (fast10 74174261973025 0 1 10 11 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 11212419327760 1 8 9 5 4 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_1 G b1_10))
                        · exact Or.inr (fast10 3986897270305 0 1 10 7 6 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 167500301993505 0 1 7 6 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 74217162429985 0 1 10 11 3 2 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 3960035829025 0 1 10 6 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 57682929721600 2 3 11 10 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6))
          · exact Or.inr (fast10 132313350611200 2 3 4 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))

theorem b910_190 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (r0_11 : G.red 0 11) (r2_8 : G.red 2 8) (r2_9 : G.red 2 9) (b3_4 : G.blue 3 4) (b1_7 : G.blue 1 7) (r5_9 : G.red 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 167499433969185 0 1 4 5 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e48 G with r6_8|b6_8
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 242250746145 0 1 9 5 4 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
      · rcases e58 G with r9_10|b9_10
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 4627659524385 0 1 9 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 167362091308065 0 1 9 2 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e21 G with r2_5|b2_5
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 113490220353825 0 1 9 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 167363437658145 0 1 9 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 167632578085665 0 1 2 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 158701310706465 0 1 2 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 167362091304225 0 1 9 3 2 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 167486551425825 0 1 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 167568736257105 0 7 6 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 167632660595745 0 1 5 2 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 151069572493345 0 1 5 4 8 9 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                              · exact Or.inr (fast10 130405143642145 0 1 4 5 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 158701310706465 0 1 2 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 167413563807345 0 6 8 9 3 2 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 167625678127905 0 1 2 8 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 169613996492560 1 4 8 9 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 57690156959265 0 1 11 10 5 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 148659998368000 2 3 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                                  · exact Or.inr (fast10 186107492980240 1 4 8 9 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 169327060014625 0 1 4 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 129743886453025 0 1 4 5 7 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 167361996260385 0 1 9 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e53 G with r7_9|b7_9
                          · rcases e4 G with r0_6|b0_6
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 167432152953345 0 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 57679414298145 0 1 11 10 8 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 186115973067280 1 2 3 9 8 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 131943984677665 0 1 2 3 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e8 G with r0_10|b0_10
                              · rcases e2 G with r0_4|b0_4
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 167559562396785 0 4 5 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 169768582132240 1 2 3 6 7 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 95148290229025 0 1 2 3 11 10 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                              · exact Or.inr (fast10 11577358435105 0 1 2 3 5 4 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 113913270453025 0 1 2 3 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 727583310625 0 1 2 3 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e4 G with r0_6|b0_6
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 129972303823905 0 1 9 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 229939479585 0 1 9 2 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 6833302950945 0 1 9 2 3 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 167625680420865 0 5 4 8 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57745843030305 0 1 11 10 8 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 167623990260225 0 2 3 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 186326422017040 1 4 5 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 663694304545 0 1 4 5 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 129743792081185 0 1 4 6 7 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e33 G with r3_9|b3_9
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 167432152953345 0 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 167357813114145 0 1 9 3 2 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 92876044837120 2 3 6 10 11 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e19 G with r1_11|b1_11
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 167363433464865 0 1 9 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 167363437658145 0 1 9 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 167495252063265 0 1 3 2 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 57681503649825 0 1 11 10 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 57617142515745 0 1 11 10 5 9 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_0 G r0_6))
                                            · exact Or.inr (fast10 129744676467745 0 1 3 2 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 75868040476705 0 1 3 11 10 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 132305010254080 2 5 4 8 9 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                                · exact Or.inr (fast10 663157441825 0 1 4 5 2 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e1 G with r0_3|b0_3
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 95056225182465 0 3 2 8 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 57176057608225 0 1 11 10 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 151078162289680 1 4 5 2 3 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
                                · exact Or.inr (fast10 57176056375585 0 1 11 10 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 130405206556705 0 1 4 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 169327060018465 0 1 4 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 726729774625 0 1 7 6 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 131943983441185 0 1 4 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · rcases e22 G with r2_6|b2_6
          · rcases e6 G with r0_8|b0_8
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 132187902968865 0 1 9 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e10 G with r1_2|b1_2
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 167363437658145 0 1 9 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 158763473978145 0 1 2 3 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 167486551425825 0 1 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 167568154559265 0 1 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167363685123105 0 1 9 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 167568221405985 0 1 2 6 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 167633986658560 2 3 5 6 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 167363685123105 0 1 9 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 95075979968545 0 1 4 3 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e21 G with r2_5|b2_5
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 158763541070625 0 1 2 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 167486551425825 0 1 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 167568736257105 0 7 6 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 167635262328865 0 1 4 5 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · exact Or.inr (fast10 167635261215760 1 4 5 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                      · exact Or.inr (fast10 113839454789665 0 1 4 5 7 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                · rcases e38 G with r4_8|b4_8
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 167363685123105 0 1 9 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 76310983094800 1 2 3 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_1 G b1_4))
                  · exact Or.inr (fast10 167635262452240 1 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
            · exact Or.inr (fast10 132603631132705 0 1 7 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
          · rcases e6 G with r0_8|b0_8
            · rcases e38 G with r4_8|b4_8
              · rcases e3 G with r0_5|b0_5
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 6833302950945 0 1 9 2 3 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 94794233152545 0 1 9 2 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 236333847585 0 1 9 2 3 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 242255680545 0 1 9 2 3 7 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_0 G r0_5))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e32 G with r3_8|b3_8
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 167482256458785 0 1 8 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 158754884044065 0 1 8 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 158561611502625 0 1 9 2 3 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 307498459905 0 3 2 9 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 94560017688865 0 1 4 5 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 10585068754465 0 1 4 5 3 2 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_0 G b0_9))
                                · exact Or.inr (fast10 186398130069760 2 6 7 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 9459500991760 1 4 5 3 2 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 6960685676560 1 4 5 8 9 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 129745211840545 0 1 4 5 3 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 92359927359265 0 1 7 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 111341272725520 1 4 8 9 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 9459497911585 0 1 4 3 2 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
    · rcases e21 G with r2_5|b2_5
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 167361996129825 0 1 9 4 5 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e1 G with r0_3|b0_3
          · rcases e18 G with r1_10|b1_10
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 113490220353825 0 1 9 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e27 G with r2_11|b2_11
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 6833297528865 0 1 9 5 4 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 111274021685025 0 1 9 8 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e58 G with r9_10|b9_10
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 167361996260385 0 1 9 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 207891044385 0 1 9 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167363685123105 0 1 9 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 111276562843425 0 1 9 8 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 167495138812785 0 3 2 5 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 129756676390945 0 1 8 6 7 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 518237078305 0 1 2 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 148868734554145 0 1 7 6 8 9 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_0 G b0_4))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 94794227423265 0 1 9 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 150633973441825 0 1 7 6 2 3 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (fast10 186189100622080 2 3 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 169686162898960 1 7 6 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 167424100114465 0 1 4 9 8 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
      · rcases e4 G with r0_6|b0_6
        · rcases e53 G with r7_9|b7_9
          · rcases e16 G with r1_8|b1_8
            · rcases e59 G with r9_11|b9_11
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 92786057578785 0 1 8 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 4894266250785 0 1 8 10 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 158894294848545 0 1 8 2 3 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 92921624201505 0 1 8 10 11 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 167431548982785 0 6 7 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 76384537042960 1 4 5 11 10 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 57755879153920 2 3 11 10 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 106071350989840 1 4 5 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 113294949110800 1 4 5 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_1 G b1_8))
          · exact Or.inr (fast10 57618473754880 2 3 11 10 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
        · exact Or.inr (fast10 131943983441185 0 1 4 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_191 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (r0_11 : G.red 0 11) (r2_8 : G.red 2 8) (r2_9 : G.red 2 9) (b3_4 : G.blue 3 4) (b1_7 : G.blue 1 7) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e6 G with r0_8|b0_8
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 132187902968865 0 1 9 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
      · rcases e48 G with r6_8|b6_8
        · rcases e10 G with r1_2|b1_2
          · rcases e43 G with r5_7|b5_7
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 158348556632865 0 1 2 8 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 8836163765025 0 1 2 6 7 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167144649130785 0 1 2 8 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 298341434145 0 1 2 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 158353137353505 0 1 2 3 8 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 40101971745 0 1 4 5 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 167157279228705 0 1 2 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 167362091308065 0 1 9 2 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 167126647854625 0 1 7 6 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 92939612741665 0 1 7 10 11 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · rcases e37 G with r4_7|b4_7
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 158348557615905 0 1 2 8 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 8836164748065 0 1 2 6 7 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 298342417185 0 1 2 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 589856769825 0 1 5 4 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 167157275296545 0 1 2 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 150633976264225 0 1 7 6 4 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                      · exact Or.inr (fast10 167126650677025 0 1 7 6 4 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 167569558340385 0 1 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e1 G with r0_3|b0_3
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 167157275050785 0 1 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 167559626236785 0 3 2 6 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 167155938362145 0 1 2 4 5 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 167568151348305 0 5 4 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 167362091304225 0 1 9 3 2 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 74081620283425 0 1 10 11 3 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 167568736257105 0 7 6 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 74288447575585 0 1 10 11 3 2 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_0 G b0_7))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e57 G with r8_11|b8_11
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 167157275050785 0 1 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 111358167221025 0 1 2 9 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167633982849825 0 1 2 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 165442144764705 0 1 2 5 4 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 167487356772385 0 1 7 8 9 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 8285064659745 0 1 2 6 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 5940077398305 0 1 5 4 10 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 167349190067745 0 1 9 8 6 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) r2_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 298084509985 0 1 5 9 8 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 167487356772385 0 1 7 8 9 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                          · exact Or.inr (fast10 158619707809825 0 1 8 9 5 4 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (fast10 158845949550625 0 1 7 6 4 5 9 8 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_0 G b0_3))
                    · exact Or.inr (fast10 167607682834465 0 1 7 6 4 5 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
          · rcases e58 G with r9_10|b9_10
            · rcases e57 G with r8_11|b8_11
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 158571920643105 0 1 9 2 3 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_0 G r0_11))
                · rcases e3 G with r0_5|b0_5
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 229622940705 0 1 9 2 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 92593179328545 0 1 9 10 11 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 129970015306785 0 1 9 2 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 92591055992865 0 1 9 10 11 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 150996561375760 1 2 3 8 9 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
                        · exact Or.inr (fast10 94560055804705 0 1 2 3 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 94560024347425 0 1 2 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 151078164509200 1 2 3 4 5 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
            · exact Or.inr (fast10 76281462403600 1 2 3 11 10 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
        · rcases e20 G with r2_4|b2_4
          · rcases e18 G with r1_10|b1_10
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 132186215089185 0 1 9 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e1 G with r0_3|b0_3
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 167363148252705 0 1 9 7 6 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 167559561413745 0 5 4 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 167349113455905 0 1 9 8 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 132187651310625 0 1 9 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 167350833775905 0 1 9 8 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 76098231171105 0 1 9 11 10 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_0 G r0_4))
                                  · exact Or.inr (fast10 111704392364065 0 1 7 6 10 11 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                              · exact Or.inr (fast10 132238664138785 0 1 7 9 8 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 57830247112960 2 3 11 10 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
                      · exact Or.inr (fast10 123579977531425 0 1 7 6 8 9 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 167568152462625 0 1 5 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 167424103063585 0 1 5 9 8 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
            · exact Or.inr (fast10 169686161915920 1 7 6 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 57755878170880 2 3 11 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
    · exact Or.inr (fast10 93021215875105 0 1 7 10 11 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e6 G with r0_8|b0_8
    · rcases e52 G with r7_8|b7_8
      · rcases e3 G with r0_5|b0_5
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 129970015306785 0 1 9 2 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · rcases e4 G with r0_6|b0_6
            · rcases e32 G with r3_8|b3_8
              · rcases e57 G with r8_11|b8_11
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 7928519611425 0 1 9 2 3 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 167363601257505 0 1 9 2 3 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 233950958625 0 1 9 2 3 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 148666007442465 0 1 9 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 132173333025825 0 1 9 2 3 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 150866900309025 0 1 9 2 3 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 444682404945 0 5 4 2 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 4625689765665 0 1 9 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 76281462403600 1 2 3 11 10 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 10138102551585 0 1 9 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167624822511105 0 6 7 8 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e16 G with r1_8|b1_8
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 111067864248945 0 2 3 8 10 11 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_1 G r1_11) r1_4 (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 111328390969360 1 4 5 9 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                                · exact Or.inr (fast10 132603407914000 1 7 6 2 3 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 186367815865360 1 7 6 2 3 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 169325670982945 0 1 7 6 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 132313350611200 2 3 4 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 132231747477760 2 3 8 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
            · exact Or.inr (fast10 92359957580065 0 1 7 10 11 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 92359927359265 0 1 7 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 57682929721600 2 3 11 10 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6))
    · exact Or.inr (fast10 662306252065 0 1 7 6 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_192 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (r0_11 : G.red 0 11) (r2_8 : G.red 2 8) (b2_9 : G.blue 2 9) (r5_8 : G.red 5 8) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e57 G with r8_11|b8_11
  · rcases e34 G with r3_10|b3_10
    · exact Or.inl (fast9 167147246679585 0 1 4 5 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 167568149328465 0 2 3 4 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_1 G r1_4) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e43 G with r5_7|b5_7
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 7732388366625 0 1 4 5 7 6 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 225071630625 0 1 9 8 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 123181109283105 0 1 4 5 7 6 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e52 G with r7_8|b7_8
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 516843309345 0 1 4 5 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 158365481371425 0 1 4 5 7 6 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 r8_11 (r11_0 G r0_11))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 167560636137585 0 4 5 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 158365380732705 0 1 4 5 7 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 167568689332305 0 7 5 4 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 113490220353825 0 1 9 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 3713694975265 0 1 10 3 2 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 74219870578465 0 1 10 11 4 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 3712020481825 0 1 10 7 6 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 3960033605665 0 1 10 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e18 G with r1_10|b1_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 158365481371425 0 1 4 5 7 6 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 r8_11 (r11_0 G r0_11))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 158365380732705 0 1 4 5 7 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 94590367629345 0 1 4 5 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 167413535867505 0 2 8 9 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 132218860233985 0 4 5 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 167157279424545 0 1 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 95285867127040 2 3 4 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 95221441511425 0 4 5 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 3712019498785 0 1 10 7 6 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 7986643363105 0 1 8 9 2 3 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 113977781920000 2 3 5 4 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_2 G b2_9))
        · rcases e48 G with r6_8|b6_8
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 23458973985 0 1 4 5 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 167413537964625 0 2 8 9 1 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e4 G with r0_6|b0_6
                · rcases e52 G with r7_8|b7_8
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 23207315745 0 1 4 5 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 57198384709665 0 1 11 10 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 158626033906305 0 2 3 9 8 5 4 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_11 (r11_0 G r0_11))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 167143791788145 0 6 7 8 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 94590365532225 0 5 4 1 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 158626872754305 0 6 7 9 8 5 4 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 3712876102945 0 1 10 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 3960065062945 0 1 10 5 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 167157531082785 0 1 4 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 94590619287585 0 1 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 307493033505 0 1 4 9 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 238778844705 0 1 9 4 5 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e7 G with r0_9|b0_9
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 167148974702625 0 1 4 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e3 G with r0_5|b0_5
                                            · rcases e55 G with r7_11|b7_11
                                              · exact Or.inl (fast9 129766149783585 0 1 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e38 G with r4_8|b4_8
                                                · rcases e51 G with r6_11|b6_11
                                                  · exact Or.inl (fast9 129766401441825 0 1 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e11 G with r1_3|b1_3
                                                    · exact Or.inl (fast9 32621539905 0 2 3 1 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e2 G with r0_4|b0_4
                                                      · rcases e32 G with r3_8|b3_8
                                                        · rcases e22 G with r2_6|b2_6
                                                          · exact Or.inl (fast9 24029390625 0 1 4 5 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                          · rcases e1 G with r0_3|b0_3
                                                            · rcases e23 G with r2_7|b2_7
                                                              · exact Or.inl (fast9 23777732385 0 1 4 5 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                              · rcases e8 G with r0_10|b0_10
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 150654572259105 0 1 4 5 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                                  · rcases e26 G with r2_10|b2_10
                                                                    · exact Or.inl (fast9 167147246675745 0 1 4 5 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                                    · rcases e53 G with r7_9|b7_9
                                                                      · exact Or.inl (fast9 306385754145 0 1 4 9 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                                                      · exact Or.inr (fast10 186093794698000 1 3 2 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                                                                · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 57176087832865 0 1 11 10 7 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 130469633163520 2 5 4 6 7 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9))
                                                      · exact Or.inr (fast10 129744676467745 0 1 3 2 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 93086557937920 2 3 5 10 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9))
                                            · exact Or.inr (fast10 57176058464545 0 1 11 10 7 6 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
                                        · exact Or.inr (fast10 53465737169185 0 1 11 5 4 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 186034368697360 1 8 9 2 3 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 53438088312865 0 1 11 5 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 167357701162785 0 1 9 4 5 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 59376471131425 0 1 11 3 2 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e1 G with r0_3|b0_3
                            · rcases e5 G with r0_7|b0_7
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 19735651185 0 3 2 8 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 186230629680400 1 6 7 3 2 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 57658335319585 0 1 11 10 3 2 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                            · exact Or.inr (fast10 57725709429025 0 1 11 10 7 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 53439685476385 0 1 11 3 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 57902724686080 2 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                · rcases e16 G with r1_8|b1_8
                  · rcases e59 G with r9_11|b9_11
                    · rcases e18 G with r1_10|b1_10
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 76098348026145 0 1 9 11 10 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 76100495477025 0 1 9 11 10 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 158900909471265 0 1 4 5 8 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 158901784215585 0 1 7 6 8 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_9 r9_11 (r11_0 G r0_11))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 158909501616705 0 2 3 1 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 9142281843745 0 1 3 2 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 111712137345025 0 6 4 5 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 113250679739425 0 1 7 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 113627659176225 0 1 4 5 9 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                        · exact Or.inr (fast10 74148492170785 0 1 10 11 3 2 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 167155838825025 0 2 3 1 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 113593471808545 0 1 3 2 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 290355373345 0 1 8 9 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 57901937271040 2 3 11 10 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9))
  · exact Or.inr (fast10 149161617137920 2 3 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))

theorem b910_193 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (r0_11 : G.red 0 11) (r2_8 : G.red 2 8) (b2_9 : G.blue 2 9) (r5_8 : G.red 5 8) (b1_4 : G.blue 1 4) (r0_6 : G.red 0 6) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e28 G with r3_4|b3_4
    · rcases e16 G with r1_8|b1_8
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 15191135265 0 1 8 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e48 G with r6_8|b6_8
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 14049315105 0 1 8 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 167138660078625 0 1 8 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 32366679585 0 1 5 4 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e7 G with r0_9|b0_9
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 225642442785 0 1 9 8 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e8 G with r0_10|b0_10
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 150645985661985 0 1 8 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 150856431789345 0 1 9 8 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 150645982455585 0 1 8 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 158357714645505 0 2 3 4 5 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 240673711905 0 1 9 5 4 3 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 22605695265 0 1 6 7 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 132218860234000 1 4 5 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 148435768682785 0 1 4 5 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 130469634515200 2 3 5 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 227707160865 0 1 9 6 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 11478707164705 0 1 4 5 3 2 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 663123884065 0 1 4 5 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 130430913448225 0 1 4 5 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 57901937271040 2 3 11 10 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9))
      · exact Or.inr (fast10 111713223604240 1 4 6 7 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
    · rcases e18 G with r1_10|b1_10
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 167559592686705 0 6 3 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 73699648929825 0 1 10 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 167560402174065 0 6 7 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e6 G with r0_8|b0_8
              · rcases e16 G with r1_8|b1_8
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 167560632873585 0 2 3 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 167559563510385 0 2 4 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 4842726634065 0 2 3 10 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_1 G r1_10) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e33 G with r3_9|b3_9
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 158571920639265 0 1 9 3 2 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_11 (r11_0 G r0_11))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 158572172297505 0 1 9 3 2 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_8 r8_11 (r11_0 G r0_11))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 158563867575585 0 1 9 3 2 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 240675931425 0 1 9 3 2 5 4 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 105789349446945 0 1 9 3 2 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e5 G with r0_7|b0_7
                                                · rcases e51 G with r6_11|b6_11
                                                  · exact Or.inl (fast9 150865138697505 0 1 9 3 2 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e26 G with r2_10|b2_10
                                                    · exact Or.inl (fast9 6833302947105 0 1 9 3 2 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · rcases e47 G with r5_11|b5_11
                                                        · exact Or.inl (fast9 158561611498785 0 1 9 3 2 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                        · rcases e1 G with r0_3|b0_3
                                                          · rcases e40 G with r4_10|b4_10
                                                            · exact Or.inl (fast9 167357696132385 0 1 9 3 2 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                            · rcases e2 G with r0_4|b0_4
                                                              · rcases e42 G with r5_6|b5_6
                                                                · exact Or.inl (fast9 232088093985 0 1 9 3 2 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                                                                · rcases e50 G with r6_10|b6_10
                                                                  · exact Or.inl (fast9 167357813114145 0 1 9 3 2 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                                  · rcases e59 G with r9_11|b9_11
                                                                    · exact Or.inl (fast9 74045236799265 0 1 10 11 9 3 2 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                                                    · rcases e14 G with r1_6|b1_6
                                                                      · exact Or.inl (fast9 167144390144625 0 2 3 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · exact Or.inr (fast10 132356299179280 1 4 5 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                                              · rcases e14 G with r1_6|b1_6
                                                                · exact Or.inl (fast9 167144390144625 0 2 3 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                                · exact Or.inr (fast10 148435740808225 0 1 6 2 3 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 167127751566625 0 1 4 5 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 113976708071680 2 4 5 7 6 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9))
                                                · exact Or.inr (fast10 113252537435425 0 1 4 5 2 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 169327060018465 0 1 4 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 75868863162145 0 1 4 11 10 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 93085672956160 2 6 7 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 111083037667905 0 2 3 1 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 76098390392865 0 1 9 11 10 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 76106828220705 0 1 9 11 10 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 76100529030945 0 1 9 11 10 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e32 G with r3_8|b3_8
                                              · rcases e55 G with r7_11|b7_11
                                                · exact Or.inl (fast9 70606410254625 0 1 9 11 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e5 G with r0_7|b0_7
                                                  · rcases e22 G with r2_6|b2_6
                                                    · exact Or.inl (fast9 70598927607585 0 1 9 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e8 G with r0_10|b0_10
                                                      · rcases e39 G with r4_9|b4_9
                                                        · exact Or.inl (fast9 74045243918625 0 1 10 11 9 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                                        · rcases e1 G with r0_3|b0_3
                                                          · rcases e26 G with r2_10|b2_10
                                                            · exact Or.inl (fast9 76106829952545 0 1 9 11 10 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                                            · rcases e2 G with r0_4|b0_4
                                                              · rcases e21 G with r2_5|b2_5
                                                                · exact Or.inl (fast9 70596386449185 0 1 9 11 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 70604977366305 0 1 9 11 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                                  · rcases e46 G with r5_10|b5_10
                                                                    · exact Or.inl (fast9 76106827237665 0 1 9 11 10 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                                                    · rcases e14 G with r1_6|b1_6
                                                                      · exact Or.inl (fast9 167144390144625 0 2 3 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · exact Or.inr (fast10 148711537976080 1 3 2 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                                                              · exact Or.inr (fast10 111052697777185 0 1 3 2 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                                          · rcases e13 G with r1_5|b1_5
                                                            · exact Or.inl (fast9 167142953923185 0 2 3 8 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                            · exact Or.inr (fast10 167127750583585 0 1 5 4 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 169327062234145 0 1 3 2 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · exact Or.inl (fast9 92801368326705 0 2 1 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                    · exact Or.inr (fast10 167128542429985 0 1 2 3 6 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 130469634146560 2 4 5 6 7 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9))
                                        · exact Or.inr (fast10 113252006966305 0 1 3 2 4 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 149065502687265 0 1 8 6 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 76100788027425 0 1 9 11 10 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 151005145019425 0 1 3 2 9 8 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 130469634515200 2 3 5 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 73690490929185 0 1 10 11 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 94834901263120 1 3 2 9 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
                                    · exact Or.inr (fast10 113595452634145 0 1 3 2 9 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 149161617137920 2 3 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 95285866144000 2 3 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 130430913448225 0 1 4 5 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 111713176418320 1 4 5 7 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 662872225825 0 1 4 5 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e49 G with r6_9|b6_9
        · rcases e3 G with r0_5|b0_5
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 113491625117985 0 1 9 6 7 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e6 G with r0_8|b0_8
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 241936918305 0 1 9 6 7 3 2 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 7929918949665 0 1 9 6 7 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e16 G with r1_8|b1_8
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 7929928876065 0 1 9 6 7 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 233347483425 0 1 9 6 7 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 158563019784225 0 1 9 6 7 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 236300293665 0 1 9 6 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 427472193825 0 1 8 4 5 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 167363437658145 0 1 9 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 307246805505 0 2 3 9 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 151132754345985 0 5 4 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 169875707422480 1 4 5 7 6 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_1 G b1_10))
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 167432407744545 0 1 5 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · exact Or.inr (fast10 169327059158305 0 1 5 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169841310979600 1 4 6 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                                    · exact Or.inr (fast10 169601936811280 1 4 5 9 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 242503387425 0 1 9 4 5 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 167359112282145 0 1 9 6 7 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 93086557937920 2 3 5 10 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9))
                                        · exact Or.inr (fast10 93085672956160 2 6 7 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                                    · exact Or.inr (fast10 3879513532705 0 1 10 7 6 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 130469634515200 2 3 5 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9))
                            · exact Or.inr (fast10 169696422933520 1 4 3 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 111713223604240 1 4 6 7 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 130430976362785 0 1 4 6 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 106215950743585 0 1 4 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 148667407272225 0 1 9 6 7 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · exact Or.inr (fast10 129743792085025 0 1 4 6 7 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_0 G b0_5))
        · rcases e6 G with r0_8|b0_8
          · rcases e13 G with r1_5|b1_5
            · rcases e2 G with r0_4|b0_4
              · rcases e55 G with r7_11|b7_11
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 158701309788225 0 4 5 1 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 11440051340560 1 4 5 3 2 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_1 G b1_10))
                · exact Or.inr (fast10 169739375756560 1 4 5 3 2 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 3712019498785 0 1 10 7 6 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 169738267494160 1 5 4 7 6 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 95221438431265 0 1 4 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e51 G with r6_11|b6_11
    · rcases e18 G with r1_10|b1_10
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 73703340640545 0 1 10 11 6 7 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
        · rcases e7 G with r0_9|b0_9
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 158555025990945 0 1 9 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 111274130180385 0 1 9 8 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
              · rcases e46 G with r5_10|b5_10
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 111276277631265 0 1 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 167349113455905 0 1 9 8 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 148455701885985 0 1 3 2 8 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 130030143865425 0 2 8 9 1 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 167363154542625 0 1 9 7 6 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 74182765316385 0 1 10 11 6 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 76447743619105 0 1 3 11 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 371390559265 0 1 3 2 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 663409211425 0 1 3 5 4 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 113977750462720 2 3 6 4 5 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 57902724686080 2 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
          · exact Or.inr (fast10 113977699029025 0 1 4 5 3 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 169759706613520 1 4 6 7 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
    · exact Or.inr (fast10 113977781920000 2 3 5 4 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_2 G b2_9))

theorem b910_194 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (r0_11 : G.red 0 11) (b2_8 : G.blue 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e45 G with r5_9|b5_9
  · rcases e49 G with r6_9|b6_9
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 167568154571265 0 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e15 G with r1_7|b1_7
        · rcases e59 G with r9_11|b9_11
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 8066821032225 0 1 7 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 167569222808145 0 2 3 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e3 G with r0_5|b0_5
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 167568959864865 0 1 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 167470243971105 0 1 7 6 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 167569308778545 0 5 1 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 130314484580385 0 1 7 6 8 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 148804309354785 0 1 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e33 G with r3_9|b3_9
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 150909665423985 0 2 3 9 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 185845502133520 1 5 4 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 11027734615585 0 1 5 4 3 2 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 186034484035840 2 8 9 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 113294948975905 0 1 5 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 95285865889825 0 1 5 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 167569306681905 0 2 1 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 94560024347425 0 1 2 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 149097192628480 2 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
        · rcases e2 G with r0_4|b0_4
          · rcases e18 G with r1_10|b1_10
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 3661300826145 0 1 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · rcases e59 G with r9_11|b9_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 3661291882785 0 1 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 94794227419425 0 1 9 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 74081866678305 0 1 10 11 5 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 111274020571425 0 1 9 8 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 130038784131105 0 1 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e16 G with r1_8|b1_8
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 92784304914465 0 1 8 10 11 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 92852904298785 0 1 8 10 11 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 130405209637120 2 4 5 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 130017258975825 0 2 3 9 1 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_1 G r1_9) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 146458392529185 0 1 9 8 10 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 129786165168400 1 6 7 5 4 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_1 G b1_8))
                                      · exact Or.inr (fast10 186034484035840 2 8 9 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                                  · exact Or.inr (fast10 132603659445520 1 6 7 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 727515953185 0 1 6 4 5 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 92786444009505 0 1 8 10 11 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 92784304914465 0 1 8 10 11 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 92784186362145 0 1 8 10 11 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e33 G with r3_9|b3_9
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 74149758273825 0 1 10 11 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 92786443421985 0 1 8 10 11 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 4754537801505 0 1 8 10 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 3798193965345 0 1 10 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e8 G with r0_10|b0_10
                                              · rcases e50 G with r6_10|b6_10
                                                · rcases e19 G with r1_11|b1_11
                                                  · exact Or.inl (fast9 132237899084385 0 2 3 9 8 1 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                  · rcases e6 G with r0_8|b0_8
                                                    · rcases e53 G with r7_9|b7_9
                                                      · exact Or.inl (fast9 4893662284065 0 1 8 10 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 4891974404385 0 1 8 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                        · exact Or.inr (fast10 186041348154640 1 7 9 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                                                    · exact Or.inr (fast10 123189131053345 0 1 7 6 4 5 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                                                · rcases e53 G with r7_9|b7_9
                                                  · rcases e39 G with r4_9|b4_9
                                                    · rcases e13 G with r1_5|b1_5
                                                      · exact Or.inl (fast9 167400651960945 0 2 3 9 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e6 G with r0_8|b0_8
                                                        · rcases e1 G with r0_3|b0_3
                                                          · rcases e27 G with r2_11|b2_11
                                                            · exact Or.inl (fast9 92921618069025 0 1 8 10 11 2 3 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                                            · rcases e5 G with r0_7|b0_7
                                                              · rcases e22 G with r2_6|b2_6
                                                                · exact Or.inl (fast9 4757078959905 0 1 8 10 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · exact Or.inl (fast9 92923597197345 0 1 8 10 11 6 7 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                                                  · rcases e25 G with r2_9|b2_9
                                                                    · rcases e30 G with r3_6|b3_6
                                                                      · exact Or.inl (fast9 4757078963745 0 1 8 10 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                                      · rcases e3 G with r0_5|b0_5
                                                                        · rcases e41 G with r4_11|b4_11
                                                                          · exact Or.inl (fast9 92921625184545 0 1 8 10 11 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                                                          · rcases e11 G with r1_3|b1_3
                                                                            · exact Or.inl (fast9 6004374254145 0 2 3 1 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                                            · exact Or.inr (fast10 148452703544080 1 3 2 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                                                                        · exact Or.inr (fast10 113250648282145 0 1 7 2 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                                    · exact Or.inr (fast10 130470457319680 2 3 4 5 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9))
                                                              · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 167127498925345 0 1 5 4 2 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 113295200637985 0 1 5 2 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 167423858909440 2 3 4 9 8 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                                                  · exact Or.inr (fast10 130406032810240 2 3 4 5 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_2 G b2_8))
                                              · exact Or.inr (fast10 169325671839265 0 1 7 6 4 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                  · exact Or.inr (fast10 92359959799585 0 1 7 10 11 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                                · exact Or.inr (fast10 130405209637120 2 4 5 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 106279776581665 0 1 7 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 6895975923825 0 4 5 9 8 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 92402772052240 1 6 7 10 11 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_1 G b1_8))
                        · exact Or.inr (fast10 150648670016545 0 1 8 2 3 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                · exact Or.inr (fast10 149097192628480 2 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
            · rcases e44 G with r5_8|b5_8
              · rcases e59 G with r9_11|b9_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 443548250625 0 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 113473041238305 0 1 9 8 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 443799908865 0 2 3 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 167500559941665 0 1 6 7 9 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e6 G with r0_8|b0_8
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 167363070984225 0 1 9 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 6834459574305 0 1 9 7 6 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 148666003491105 0 1 9 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 111551192367105 0 4 5 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 150634071615265 0 1 7 4 5 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 169694997022480 1 6 7 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 3342649952545 0 1 10 7 6 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 111777647982625 0 1 6 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 94794299277345 0 1 9 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 113913357410560 2 3 5 4 6 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e48 G with r6_8|b6_8
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 167432156217345 0 4 5 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 169548674721040 1 7 9 8 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 169342566622480 1 7 6 8 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 169905198749200 1 7 6 4 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 169351153223440 1 7 6 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
          · rcases e42 G with r5_6|b5_6
            · rcases e18 G with r1_10|b1_10
              · rcases e57 G with r8_11|b8_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 3661291882785 0 1 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 3661583354145 0 1 10 8 9 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 3659435903265 0 1 10 8 9 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 74101079607585 0 1 10 11 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 167568203907105 0 1 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 111051808602145 0 1 6 7 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 93012617750305 0 1 7 10 11 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                · exact Or.inr (fast10 92385561970465 0 1 7 10 11 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 167363689316385 0 1 9 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 73699642988065 0 1 10 11 3 2 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e7 G with r0_9|b0_9
              · rcases e59 G with r9_11|b9_11
                · rcases e16 G with r1_8|b1_8
                  · rcases e10 G with r1_2|b1_2
                    · rcases e39 G with r4_9|b4_9
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 167569306694145 0 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 167568153576225 0 1 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e19 G with r1_11|b1_11
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 167469371573025 0 1 2 3 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 150633971349025 0 1 7 6 5 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                              · exact Or.inr (fast10 57176055519265 0 1 11 10 7 6 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 130405208654080 2 5 4 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8))
                      · exact Or.inr (fast10 653713368865 0 1 7 6 5 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                    · exact Or.inr (fast10 94560023364385 0 1 2 3 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 113264881718305 0 1 8 2 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 92802164365345 0 1 7 10 11 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_0 G b0_4))
              · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e41 G with r4_11|b4_11
      · rcases e43 G with r5_7|b5_7
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 167569278369825 0 1 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 111276437471265 0 1 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
            · exact Or.inr (fast10 150932180465185 0 1 6 9 8 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
        · exact Or.inr (fast10 57837512761600 2 3 11 10 7 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8))
      · exact Or.inr (fast10 95221441634560 2 3 5 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
  · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))

theorem b910_195 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (_r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (b0_11 : G.blue 0 11) (r1_2 : G.red 1 2) (r2_5 : G.red 2 5) (r0_9 : G.red 0 9) (b4_11 : G.blue 4 11) (r1_6 : G.red 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · exact Or.inl (fast9 113903941976625 0 2 1 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e24 G with r2_8|b2_8
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 653965723425 0 1 6 7 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e51 G with r6_11|b6_11
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 113903693464065 0 2 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 113903690330625 0 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 76510597777185 0 1 6 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e12 G with r1_4|b1_4
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 8349420840225 0 1 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 113903690318385 0 2 1 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 75892131301665 0 1 6 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · exact Or.inr (fast10 186325081096225 0 1 7 5 4 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 93013791474465 0 1 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 185818880899105 0 1 4 6 7 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186261998620705 0 1 4 5 3 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 176212180160545 0 1 8 9 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
        · rcases e33 G with r3_9|b3_9
          · rcases e43 G with r5_7|b5_7
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 654251065905 0 2 1 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 113285186717985 0 1 6 7 5 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 8350545741345 0 1 6 7 5 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 10411843806480 1 6 7 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                    · exact Or.inr (fast10 179222952236065 0 1 10 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · rcases e12 G with r1_4|b1_4
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 113902538195505 0 2 1 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 654818148945 0 2 5 4 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 6141807658785 0 1 4 5 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e18 G with r1_10|b1_10
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 8350574064225 0 2 3 7 6 1 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 6895972659825 0 2 3 9 8 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 57814562637345 0 1 11 10 8 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 3934197929505 0 1 10 8 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 149078319236385 0 1 4 5 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 53075754115105 0 1 11 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e22 G with r2_6|b2_6
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 3661862299425 0 1 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 113902537082145 0 1 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 113902536098385 0 2 5 4 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 53367659779105 0 1 11 2 3 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                · exact Or.inr (fast10 167497184846080 2 3 5 4 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6))
                              · exact Or.inr (fast10 176211928379425 0 1 8 9 4 5 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 149078319236385 0 1 4 5 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                            · exact Or.inr (fast10 179875214589985 0 1 10 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 179222379599905 0 1 10 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 113977781920000 2 3 5 4 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_2 G b2_9))
              · rcases e26 G with r2_10|b2_10
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 7238144001825 0 1 6 7 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e23 G with r2_7|b2_7
                      · rcases e6 G with r0_8|b0_8
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 131981180405025 0 1 6 7 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 9316908164385 0 1 6 7 2 3 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 7178014463265 0 1 6 7 2 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                              · exact Or.inr (fast10 167633920172065 0 1 4 5 7 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 113903656764705 0 1 6 7 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 123190806533665 0 1 4 5 3 2 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e59 G with r9_11|b9_11
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 8350859281185 0 1 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 92809998661665 0 1 6 10 11 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 4831897389345 0 1 6 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · exact Or.inr (fast10 176138912818945 0 8 9 4 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176576578934305 0 1 4 5 3 2 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 185819482773025 0 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176439676851745 0 1 4 5 3 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 183620744730145 0 1 4 5 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
          · rcases e16 G with r1_8|b1_8
            · rcases e12 G with r1_4|b1_4
              · rcases e44 G with r5_8|b5_8
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 653966464545 0 1 6 7 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 8349420840225 0 1 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 652909883985 0 2 3 6 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_1 G r1_6) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 113902537082145 0 1 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 654818148945 0 2 5 4 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e46 G with r5_10|b5_10
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 149078319236385 0 1 4 5 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 8349423055425 0 2 3 1 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 176576679718945 0 1 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 186042255089920 2 3 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 176503378972705 0 1 5 4 6 7 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186034484035585 0 8 9 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e23 G with r2_7|b2_7
                  · rcases e26 G with r2_10|b2_10
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 95210839410465 0 1 4 5 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 654533920545 0 1 4 5 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 8350762993185 0 1 4 5 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 113902537082145 0 1 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 186043073962240 2 3 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 186043073961985 0 3 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 169550399545600 2 3 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                  · exact Or.inr (fast10 150859238744320 2 3 9 8 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
              · rcases e52 G with r7_8|b7_8
                · rcases e26 G with r2_10|b2_10
                  · rcases e22 G with r2_6|b2_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 149079724131105 0 1 2 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 113902588265505 0 1 6 2 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e4 G with r0_6|b0_6
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 6629437539105 0 1 2 5 4 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 444684632865 0 1 2 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 40925148705 0 1 3 4 5 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 6619677656865 0 1 6 7 8 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 8350255306305 0 6 7 1 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 111083037668385 0 1 3 2 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 176511150026785 0 1 7 6 4 5 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 654251066145 0 1 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 646262883105 0 1 2 5 4 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 186232051413025 0 1 3 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186116083167265 0 1 3 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176576428060705 0 1 3 5 4 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 132356300296225 0 1 4 5 3 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 130405206556705 0 1 4 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 185819734431265 0 1 4 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 183620744730145 0 1 4 5 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176366544965665 0 1 4 5 3 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176212180160545 0 1 8 9 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · rcases e53 G with r7_9|b7_9
      · rcases e6 G with r0_8|b0_8
        · rcases e45 G with r5_9|b5_9
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 589827539505 0 2 1 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 76373167180065 0 1 6 11 10 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e58 G with r9_10|b9_10
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 9179475935265 0 1 6 7 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e16 G with r1_8|b1_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 9315790701345 0 1 2 3 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 9317226922785 0 1 2 3 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 9317478581025 0 1 2 3 6 7 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 132392371421985 0 1 2 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 8067081046305 0 1 6 7 9 8 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 93022385086720 2 3 5 10 11 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 130405276852480 2 3 5 4 7 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_2 G b2_8))
                      · exact Or.inr (fast10 175937302254625 0 1 8 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 149097192628480 2 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 132604518211840 2 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
          · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
        · exact Or.inr (fast10 185828325606145 0 8 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e50 G with r6_10|b6_10
        · rcases e12 G with r1_4|b1_4
          · rcases e46 G with r5_10|b5_10
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 8349423055425 0 2 3 1 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 176357666010145 0 1 3 2 8 9 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 93022670168320 2 3 5 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
          · exact Or.inr (fast10 176504101361185 0 1 4 5 3 2 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 130406031827200 2 3 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_2 G b2_8))

theorem b910_196 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (b0_11 : G.blue 0 11) (r1_2 : G.red 1 2) (r2_5 : G.red 2 5) (r0_9 : G.red 0 9) (b4_11 : G.blue 4 11) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · rcases e51 G with r6_11|b6_11
    · exact Or.inl (fast9 113903690318625 0 1 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
    · rcases e52 G with r7_8|b7_8
      · rcases e26 G with r2_10|b2_10
        · rcases e42 G with r5_6|b5_6
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 113903410348545 0 2 7 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 4421258380065 0 1 2 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e53 G with r7_9|b7_9
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 5018793345825 0 1 2 10 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 113902537082145 0 1 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 8350580343585 0 1 2 7 6 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 654820246305 0 1 2 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 181420549445665 0 1 6 7 10 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 76512560677665 0 1 2 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 95221442609185 0 1 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 181420550424865 0 1 6 7 10 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 653999407905 0 1 2 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 176292360589345 0 1 6 7 9 8 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_0 G b0_11))
          · rcases e38 G with r4_8|b4_8
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 93011818513185 0 1 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 646262883105 0 1 2 5 4 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 113903874880545 0 1 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 149078319366945 0 1 2 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 7732384576545 0 1 3 2 7 6 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 654183969825 0 1 3 2 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 8350825723425 0 1 3 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 297972348705 0 1 3 9 8 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) r2_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 94781347268385 0 1 9 8 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 654717376065 0 4 5 1 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e20 G with r2_4|b2_4
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 224790120225 0 1 9 8 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 176510358287905 0 1 5 4 6 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 185819733574945 0 1 5 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 176212180160545 0 1 8 9 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 149097161162785 0 1 6 4 5 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 176574751336225 0 1 6 4 5 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e33 G with r3_9|b3_9
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 8350859277345 0 1 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 636467119905 0 1 7 8 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 32368899105 0 1 3 2 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 31769244705 0 1 3 2 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 645662245665 0 1 2 6 7 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 5050888303905 0 1 3 10 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_2 G r2_10) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                              · exact Or.inr (fast10 186161942659105 0 1 7 6 9 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 111567204646945 0 1 6 7 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 111051808605985 0 1 6 7 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 92359926376225 0 1 7 10 11 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 111532844941345 0 1 6 7 10 11 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 176574751336225 0 1 6 4 5 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e39 G with r4_9|b4_9
                      · rcases e44 G with r5_8|b5_8
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 444684632865 0 1 2 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57827446424865 0 1 11 10 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 650235101985 0 1 2 3 6 7 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 93003229692705 0 1 2 10 11 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 150660746380065 0 1 2 5 4 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 9923392242465 0 1 2 5 4 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 10273569522465 0 1 2 3 9 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 10120827635745 0 1 9 8 5 4 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_2 G r2_7) r2_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 176512003551265 0 1 3 5 4 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 169840291950625 0 1 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 95221442424865 0 1 3 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 186253525921825 0 1 3 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186232051413025 0 1 3 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176355779556385 0 1 3 2 8 9 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
            · rcases e1 G with r0_3|b0_3
              · rcases e53 G with r7_9|b7_9
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 111274020083745 0 1 9 8 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 4833851511585 0 1 2 10 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e16 G with r1_8|b1_8
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 7985787082785 0 1 8 9 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 113538802685985 0 1 8 9 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 113607253727265 0 1 8 7 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 4756256888865 0 1 8 10 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 186397341663265 0 1 6 3 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 176574752576545 0 1 6 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 185832620449825 0 1 8 4 5 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 176364302386465 0 1 6 3 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186326473572385 0 1 6 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e59 G with r9_11|b9_11
                · rcases e49 G with r6_9|b6_9
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 132367754725665 0 1 8 7 6 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (fast10 167140637581345 0 1 8 4 5 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 186253525131265 0 3 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e43 G with r5_7|b5_7
                  · rcases e11 G with r1_3|b1_3
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 654720709665 0 1 3 2 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 130332195692800 2 3 5 6 7 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4))
                    · exact Or.inr (fast10 132377774137360 1 3 5 4 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                  · exact Or.inr (fast10 158910624735265 0 1 6 7 5 4 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_0 G b0_3))
        · exact Or.inr (fast10 181420551665185 0 1 6 7 10 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
      · rcases e39 G with r4_9|b4_9
        · rcases e3 G with r0_5|b0_5
          · rcases e33 G with r3_9|b3_9
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 5722885589025 0 1 9 8 10 6 7 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_0 G r0_5))
              · rcases e26 G with r2_10|b2_10
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 111275901192225 0 1 9 8 10 11 7 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_5 (r5_0 G r0_5))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 4891977737505 0 1 8 10 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 148803446391585 0 1 2 3 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57655650968865 0 1 11 10 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 76373118419745 0 1 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 175935910742305 0 1 8 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176356785686305 0 1 6 7 8 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 129756424609825 0 1 8 7 6 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                · exact Or.inr (fast10 181420551665185 0 1 6 7 10 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176356785221665 0 1 6 7 8 9 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
          · rcases e25 G with r2_9|b2_9
            · rcases e32 G with r3_8|b3_8
              · rcases e58 G with r9_10|b9_10
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 111686337442305 0 2 3 8 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 132574366156065 0 1 8 3 2 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57608405190945 0 1 11 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 564369376545 0 1 8 3 2 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 92784187345185 0 1 8 10 11 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · exact Or.inr (fast10 123580228206625 0 1 6 7 8 9 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 148732094513185 0 1 6 9 8 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10136128353825 0 1 9 4 5 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 169338840973345 0 1 8 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 148868996042785 0 1 6 7 8 9 10 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_0 G b0_5))
              · rcases e40 G with r4_10|b4_10
                · rcases e59 G with r9_11|b9_11
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 94845771647265 0 1 8 9 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · exact Or.inr (fast10 185832620572705 0 1 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 111567205077025 0 1 6 7 10 11 9 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_5 (b5_0 G b0_5))
                · exact Or.inr (fast10 185840071893025 0 1 6 7 8 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176430078203905 0 5 4 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 176356785098785 0 1 6 7 8 9 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 185819668440865 0 1 6 4 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_197 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (b0_11 : G.blue 0 11) (r1_2 : G.red 1 2) (r2_5 : G.red 2 5) (b0_9 : G.blue 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e15 G with r1_7|b1_7
    · rcases e25 G with r2_9|b2_9
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 94588937210145 0 1 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 111274021554465 0 1 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e48 G with r6_8|b6_8
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 225041647905 0 1 9 8 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e18 G with r1_10|b1_10
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 73698786707745 0 1 10 11 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 129764727720225 0 1 7 6 8 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 6619425868065 0 1 7 6 8 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 130314475145505 0 1 7 6 8 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e22 G with r2_6|b2_6
                              · rcases e11 G with r1_3|b1_3
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 19199768865 0 1 3 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 30942857505 0 1 7 6 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 30947173665 0 1 7 6 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 225895065360 1 3 9 8 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_1 G r1_7))
                                        · rcases e16 G with r1_8|b1_8
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 150650866698000 1 7 6 8 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_1 G r1_10))
                                            · exact Or.inr (fast10 130430978463745 0 5 4 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 176212180160545 0 1 8 9 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 167814946435105 0 1 3 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 636249016080 1 7 6 8 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_1 G r1_9))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 18884342385 0 2 3 8 6 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 185819734431265 0 1 4 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 93047901886465 0 5 4 10 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e23 G with r2_7|b2_7
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 18883360545 0 1 3 8 6 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) (r4_0 G r0_4))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 111070152767265 0 1 3 8 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e49 G with r6_9|b6_9
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57198377985825 0 1 11 10 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e44 G with r5_8|b5_8
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 579978216225 0 1 2 3 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 579975996705 0 1 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 509109875745 0 1 3 2 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 123835051628065 0 1 4 5 3 2 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
                                                · exact Or.inr (fast10 53504387863585 0 1 11 2 3 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 60100895506465 0 1 11 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 113939194201345 0 4 5 3 2 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 167814946435105 0 1 3 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                · exact Or.inr (fast10 176074488309505 0 9 8 4 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 93085672955905 0 6 7 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 176074741208065 0 9 8 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · rcases e49 G with r6_9|b6_9
                  · rcases e44 G with r5_8|b5_8
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 22356125985 0 1 7 6 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 22356256545 0 1 7 6 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 148804309354785 0 1 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (fast10 179221560723745 0 1 10 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 4025464748065 0 1 10 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 109578667098145 0 1 10 7 6 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 74356779077665 0 1 10 11 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
            · rcases e12 G with r1_4|b1_4
              · rcases e23 G with r2_7|b2_7
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 148462258770960 1 4 5 2 3 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 7724904633360 1 4 5 2 3 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e18 G with r1_10|b1_10
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 654247622160 1 4 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 362757567105 0 2 3 8 9 6 7 1 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_4 (r4_0 G r0_4))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57196088485665 0 1 11 10 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 60101496143905 0 1 11 4 5 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 53504426524705 0 1 11 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 106280983539745 0 1 3 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 74393269522465 0 1 10 11 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 95285866020865 0 4 5 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 176073602594305 0 9 8 6 7 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
              · rcases e43 G with r5_7|b5_7
                · rcases e34 G with r3_10|b3_10
                  · rcases e22 G with r2_6|b2_6
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 94588874295585 0 1 7 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 95285867118625 0 1 4 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 185819734431265 0 1 4 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 7324936917025 0 1 4 5 3 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 130469702336545 0 1 4 5 7 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 185957174625025 0 9 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e38 G with r4_8|b4_8
      · rcases e58 G with r9_10|b9_10
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 92590913816865 0 1 9 10 11 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · exact Or.inr (fast10 141464216891425 0 1 7 6 4 5 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 151321166835745 0 1 7 6 4 5 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
      · exact Or.inr (fast10 93085639401505 0 1 7 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 185970059526145 0 9 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_198 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (b0_11 : G.blue 0 11) (r1_2 : G.red 1 2) (b2_5 : G.blue 2 5) (r3_8 : G.red 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e18 G with r1_10|b1_10
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 150995849982480 1 2 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
      · rcases e12 G with r1_4|b1_4
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 94794290333985 0 1 9 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e33 G with r3_9|b3_9
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 482483603745 0 1 4 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 3798193965345 0 1 10 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 6970736347425 0 1 4 5 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 57545996181760 2 3 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e22 G with r2_6|b2_6
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 443539491105 0 1 4 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 442469943585 0 1 4 5 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 3661862430480 1 4 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 4840512260385 0 1 4 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186179188621345 0 1 7 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 57682929721600 2 3 11 10 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6))
                      · exact Or.inr (fast10 57829430206720 2 3 11 10 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
            · rcases e52 G with r7_8|b7_8
              · rcases e7 G with r0_9|b0_9
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 31763695905 0 1 4 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 3936209928225 0 1 10 8 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 76512560677665 0 1 2 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 641963803425 0 1 2 3 8 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 76512560873505 0 1 4 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 6143816516385 0 1 2 3 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 646258705185 0 1 2 3 4 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                            · rcases e13 G with r1_5|b1_5
                                              · rcases e30 G with r3_6|b3_6
                                                · exact Or.inl (fast9 23207315745 0 1 4 5 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e31 G with r3_7|b3_7
                                                  · exact Or.inl (fast9 641967808545 0 1 4 5 8 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 6971604371745 0 1 7 6 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e24 G with r2_8|b2_8
                                                      · rcases e48 G with r6_8|b6_8
                                                        · rcases e11 G with r1_3|b1_3
                                                          · rcases e23 G with r2_7|b2_7
                                                            · exact Or.inl (fast9 641967785505 0 1 4 5 8 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                                            · rcases e14 G with r1_6|b1_6
                                                              · rcases e59 G with r9_11|b9_11
                                                                · exact Or.inl (fast9 94862993033505 0 1 6 9 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                                · rcases e20 G with r2_4|b2_4
                                                                  · exact Or.inl (fast9 646263866145 0 1 2 4 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                                                  · rcases e5 G with r0_7|b0_7
                                                                    · exact Or.inl (fast9 509361783345 0 2 1 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 186367813645825 0 7 6 4 5 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 185819669677345 0 1 6 3 2 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 186398732919040 2 3 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                                      · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                              · exact Or.inr (fast10 185819733578785 0 1 5 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 185818344163105 0 1 7 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 94783362638080 2 3 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                  · exact Or.inr (fast10 176139165713665 0 8 9 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 186043073962240 2 3 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 167351096254720 2 3 9 8 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                    · exact Or.inr (fast10 176209782134305 0 1 8 9 3 2 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 185957174621185 0 9 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 129967197856000 2 3 9 8 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
        · rcases e52 G with r7_8|b7_8
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 3798193965345 0 1 10 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e4 G with r0_6|b0_6
              · rcases e57 G with r8_11|b8_11
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 92868081353265 0 2 1 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 186300653331745 0 1 4 5 2 3 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 94783362638080 2 3 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 131943983441185 0 1 4 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · rcases e7 G with r0_9|b0_9
            · rcases e45 G with r5_9|b5_9
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 130382456439585 0 1 2 3 8 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                · rcases e34 G with r3_10|b3_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 111669158560545 0 1 2 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e25 G with r2_9|b2_9
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 130382330610465 0 1 2 3 8 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 5723194943265 0 1 9 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 130313753740065 0 1 2 3 8 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_0 G r0_6))
                              · exact Or.inr (fast10 176576578934305 0 1 4 5 3 2 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 176366544946465 0 1 4 5 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 131943983441185 0 1 4 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 183620744733985 0 1 4 5 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 3936203331105 0 1 10 8 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 176293111109665 0 1 4 5 9 8 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 123873303684385 0 1 4 5 2 3 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 179221560727585 0 1 10 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
  · rcases e2 G with r0_4|b0_4
    · rcases e13 G with r1_5|b1_5
      · rcases e52 G with r7_8|b7_8
        · rcases e18 G with r1_10|b1_10
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 129763855909665 0 1 2 3 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e38 G with r4_8|b4_8
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 73699038365985 0 1 10 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 23211885345 0 1 2 3 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 6893431501425 0 2 3 9 8 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 94575188849265 0 2 3 8 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 94783362638080 2 3 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 57691454644480 2 3 11 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 179221560727585 0 1 10 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 57682898264320 2 3 11 10 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
      · rcases e52 G with r7_8|b7_8
        · rcases e33 G with r3_9|b3_9
          · rcases e26 G with r2_10|b2_10
            · rcases e38 G with r4_8|b4_8
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 129763855909665 0 1 2 3 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 23211885345 0 1 2 3 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 92395316773665 0 1 2 10 11 6 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_0 G r0_4))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 371255231265 0 1 2 3 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 8065957577505 0 1 2 3 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 148803437544225 0 1 2 3 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 111086913795105 0 1 3 2 10 11 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 129982890853665 0 1 9 3 2 10 11 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 9020774115105 0 1 9 8 7 3 2 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 176512002184225 0 1 5 2 3 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 182009560563745 0 1 5 4 10 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 176209714911265 0 1 8 9 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186253524861985 0 1 5 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186253525123105 0 1 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 183620139784225 0 1 5 4 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 186232050045985 0 1 5 2 3 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186262081503265 0 1 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e16 G with r1_8|b1_8
      · rcases e13 G with r1_5|b1_5
        · rcases e33 G with r3_9|b3_9
          · rcases e38 G with r4_8|b4_8
            · rcases e14 G with r1_6|b1_6
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 94589188868385 0 1 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e7 G with r0_9|b0_9
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 31194515745 0 1 6 7 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 76373111638305 0 1 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 94588068202785 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 76510597777185 0 1 6 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 57827446424145 0 2 11 10 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 94862952641040 1 2 3 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 645657560865 0 1 5 6 7 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 645590714145 0 1 5 4 7 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                          · rcases e6 G with r0_8|b0_8
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 7237023336225 0 1 5 4 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                              · rcases e19 G with r1_11|b1_11
                                                · rcases e50 G with r6_10|b6_10
                                                  · exact Or.inl (fast9 3944189298465 0 1 10 6 7 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                  · rcases e15 G with r1_7|b1_7
                                                    · rcases e57 G with r8_11|b8_11
                                                      · rcases e46 G with r5_10|b5_10
                                                        · exact Or.inl (fast9 93003225007905 0 1 5 10 11 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                        · rcases e40 G with r4_10|b4_10
                                                          · exact Or.inl (fast9 6141806675745 0 1 5 4 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                          · rcases e48 G with r6_8|b6_8
                                                            · rcases e34 G with r3_10|b3_10
                                                              · exact Or.inl (fast9 113271175940385 0 1 5 4 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                              · rcases e44 G with r5_8|b5_8
                                                                · rcases e12 G with r1_4|b1_4
                                                                  · rcases e28 G with r3_4|b3_4
                                                                    · exact Or.inl (fast9 22605695265 0 1 6 7 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                                                    · rcases e20 G with r2_4|b2_4
                                                                      · exact Or.inl (fast9 641074628385 0 1 6 7 8 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                                      · rcases e5 G with r0_7|b0_7
                                                                        · exact Or.inl (fast9 32621539905 0 2 3 1 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                                        · exact Or.inr (fast10 130294966539265 0 4 5 2 3 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                                  · exact Or.inr (fast10 183620996392225 0 1 4 5 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 186180225736960 2 3 5 8 9 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_2 G b2_11))
                                                            · exact Or.inr (fast10 169906057519360 2 3 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                                                      · exact Or.inr (fast10 169841633009920 2 3 5 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                                                    · exact Or.inr (fast10 185818344159265 0 1 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 59375651276065 0 1 11 3 2 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 106216557794305 0 4 5 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186262081511680 2 3 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 186253524993025 0 4 5 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 179221560727585 0 1 10 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 113939194205185 0 4 5 2 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 111051808602145 0 1 6 7 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 57691454644480 2 3 11 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 186232050177025 0 4 5 2 3 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 113251999962145 0 1 5 2 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · exact Or.inr (fast10 176209714911265 0 1 8 9 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))

theorem b910_199 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_9 : G.red 1 9) (b3_11 : G.blue 3 11) (b3_5 : G.blue 3 5) (b7_10 : G.blue 7 10) (b0_11 : G.blue 0 11) (r1_2 : G.red 1 2) (b2_5 : G.blue 2 5) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e16 G with r1_8|b1_8
    · rcases e59 G with r9_11|b9_11
      · rcases e53 G with r7_9|b7_9
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 132393776198160 1 2 3 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
          · rcases e12 G with r1_4|b1_4
            · rcases e6 G with r0_8|b0_8
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 590395736625 0 2 1 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 132393709093665 0 1 2 3 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 8067072690465 0 1 6 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 590390506065 0 2 3 4 1 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_1 G r1_4) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e45 G with r5_9|b5_9
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 132325262426145 0 1 4 5 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 132256370982945 0 1 4 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 132393712484385 0 1 5 4 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e25 G with r2_9|b2_9
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 132254933582625 0 1 2 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 132254934565665 0 1 2 9 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 113627659176225 0 1 4 5 9 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                                · rcases e58 G with r9_10|b9_10
                                                  · rcases e49 G with r6_9|b6_9
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 9317231296545 0 1 4 5 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                      · rcases e33 G with r3_9|b3_9
                                                        · rcases e23 G with r2_7|b2_7
                                                          · exact Or.inl (fast9 132393524527905 0 1 2 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                          · rcases e18 G with r1_10|b1_10
                                                            · rcases e46 G with r5_10|b5_10
                                                              · exact Or.inl (fast9 9178352861985 0 1 2 3 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                              · rcases e15 G with r1_7|b1_7
                                                                · rcases e19 G with r1_11|b1_11
                                                                  · rcases e20 G with r2_4|b2_4
                                                                    · exact Or.inl (fast9 132392372405025 0 1 2 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                    · rcases e22 G with r2_6|b2_6
                                                                      · exact Or.inl (fast9 132393776186145 0 1 2 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                      · rcases e40 G with r4_10|b4_10
                                                                        · exact Or.inl (fast9 9178351878945 0 1 2 3 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                        · rcases e50 G with r6_10|b6_10
                                                                          · exact Or.inl (fast9 9180073181985 0 1 2 3 9 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                          · rcases e38 G with r4_8|b4_8
                                                                            · exact Or.inl (fast9 111548890843425 0 1 4 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                                            · rcases e3 G with r0_5|b0_5
                                                                              · exact Or.inl (fast9 76373118419505 0 2 1 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                                              · exact Or.inr (fast10 185836912207105 0 5 4 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · exact Or.inl (fast9 482739827265 0 2 3 1 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                                    · exact Or.inr (fast10 61574640981025 0 1 11 2 3 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 185818379932705 0 1 7 2 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 179222952232225 0 1 10 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 130405208654080 2 5 4 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8))
                                                    · exact Or.inr (fast10 95221442617600 2 3 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                                                  · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                          · exact Or.inr (fast10 130469633163520 2 5 4 6 7 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9))
                                        · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186107498471680 2 3 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 186107499454720 2 3 8 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 132392372405025 0 1 2 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · exact Or.inr (fast10 186116085932065 0 1 5 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185819733574945 0 1 5 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185819668444705 0 1 6 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185828325602305 0 8 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185819734435105 0 1 4 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e13 G with r1_5|b1_5
          · rcases e2 G with r0_4|b0_4
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 4831847199345 0 2 3 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 57608405320305 0 2 11 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 186261258338560 2 5 4 6 7 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 186326422017025 0 4 5 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186326421885985 0 1 5 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 94847787147520 2 3 8 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
    · exact Or.inr (fast10 185832620572705 0 1 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 185970059526145 0 9 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_200 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r1_5 : G.red 1 5) (_b4_8 : G.blue 4 8) (b5_9 : G.blue 5 9) (r7_10 : G.red 7 10) (b5_6 : G.blue 5 6) (r2_7 : G.red 2 7) (b4_9 : G.blue 4 9) (b3_4 : G.blue 3 4) (r0_7 : G.red 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 111070273370145 0 1 5 8 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
  · rcases e40 G with r4_10|b4_10
    · exact Or.inl (fast9 111053093763105 0 1 5 4 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
    · rcases e15 G with r1_7|b1_7
      · rcases e9 G with r0_11|b0_11
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 163162317948705 0 1 7 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
          · rcases e4 G with r0_6|b0_6
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 76375658607105 0 2 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e26 G with r2_10|b2_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 87963232134945 0 1 5 4 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 165223902250785 0 1 7 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 167157275046945 0 1 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 92361278383905 0 1 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 75894370613025 0 1 3 11 10 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 76529998700800 2 3 4 11 10 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e51 G with r6_11|b6_11
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 123147855881505 0 1 5 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 96796550391585 0 1 7 6 11 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · exact Or.inr (fast10 663696520225 0 1 3 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 75867921920625 0 2 3 11 10 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 150978419110945 0 1 3 2 9 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                          · exact Or.inr (fast10 169668496602145 0 1 3 2 9 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 87963232134945 0 1 5 4 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 129743717697825 0 1 5 4 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 169550114464000 2 3 9 8 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (fast10 169760851697920 2 3 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
            · rcases e51 G with r6_11|b6_11
              · rcases e34 G with r3_10|b3_10
                · rcases e52 G with r7_8|b7_8
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 7733360485665 0 1 5 4 2 3 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 126462459939105 0 1 10 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 165507370079265 0 1 7 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 74011054208545 0 1 10 11 9 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 243109614625 0 1 9 2 3 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 127557676599585 0 1 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 7984521962785 0 1 8 9 2 3 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
              · rcases e16 G with r1_8|b1_8
                · rcases e11 G with r1_3|b1_3
                  · rcases e26 G with r2_10|b2_10
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 6006914429985 0 1 3 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 167569491244065 0 1 3 2 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 167157275046945 0 1 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 167127382570785 0 1 3 5 4 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 113252118116385 0 1 3 5 4 11 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_0 G r0_7))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 167157445969185 0 1 5 3 2 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 243109614625 0 1 9 2 3 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 167332100396065 0 1 9 2 3 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                    · exact Or.inr (fast10 167332098172705 0 1 9 5 4 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                  · exact Or.inr (fast10 167469539341345 0 1 3 2 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                · exact Or.inr (fast10 167413698487585 0 1 8 9 2 3 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
        · rcases e30 G with r3_6|b3_6
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 113284929837345 0 1 7 6 3 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e50 G with r6_10|b6_10
              · rcases e55 G with r7_11|b7_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 127545046501665 0 1 5 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 186040812266785 0 1 9 8 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 176147749365025 0 1 9 8 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186040938095905 0 1 9 8 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e25 G with r2_9|b2_9
            · rcases e50 G with r6_10|b6_10
              · rcases e52 G with r7_8|b7_8
                · rcases e10 G with r1_2|b1_2
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 94560268323105 0 1 5 4 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 7178235939105 0 1 5 4 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 186042788872225 0 1 9 8 5 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 128669502703905 0 1 7 6 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 176510362600225 0 1 2 3 6 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186042246787105 0 1 9 8 7 6 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186040943276065 0 1 9 8 5 4 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186023732073505 0 1 9 2 3 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e25 G with r2_9|b2_9
        · rcases e9 G with r0_11|b0_11
          · rcases e1 G with r0_3|b0_3
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 165225110184705 0 3 2 9 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
              · rcases e7 G with r0_9|b0_9
                · rcases e24 G with r2_8|b2_8
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 148460963665185 0 1 6 7 2 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 88613768685345 0 1 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 113903405126145 0 2 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 167157177779745 0 1 5 4 7 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 57610694829825 0 3 11 10 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 225927788065 0 1 9 8 5 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_4 b4_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 169325735736865 0 1 7 4 5 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 111776566293520 1 6 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 76592739416080 1 7 6 11 10 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 95284730724385 0 1 7 6 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 131943814685985 0 1 5 4 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
              · exact Or.inr (fast10 507684366625 0 1 7 6 5 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 186325149417505 0 1 7 6 5 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e9 G with r0_11|b0_11
          · rcases e30 G with r3_6|b3_6
            · rcases e6 G with r0_8|b0_8
              · rcases e51 G with r6_11|b6_11
                · rcases e27 G with r2_11|b2_11
                  · rcases e1 G with r0_3|b0_3
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 76456440902145 0 2 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 158331154232865 0 1 5 4 7 2 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_11 (r11_0 G r0_11))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 87963483797025 0 1 5 4 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 9897873007905 0 1 5 4 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 78719855112705 0 2 3 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 61613285594145 0 1 11 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 57902190886945 0 1 11 10 4 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 169832475000865 0 1 7 6 5 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 580699662625 0 1 7 6 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 109441219325985 0 1 10 7 6 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 130430158608400 1 7 6 5 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_1 G b1_9))
                    · exact Or.inr (fast10 169832189528080 1 7 6 4 5 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 113903405126145 0 2 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 95246067665185 0 1 7 6 11 10 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 662303045665 0 1 7 6 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e8 G with r0_10|b0_10
              · rcases e6 G with r0_8|b0_8
                · rcases e51 G with r6_11|b6_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 109441219325985 0 1 10 7 6 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 94558881383025 0 2 7 6 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 516278605345 0 1 7 6 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 11438094107920 1 7 6 3 2 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_1 G b1_10))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e19 G with r1_11|b1_11
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 111051757134705 0 3 2 7 10 11 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 516278605345 0 1 7 6 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 186230377039120 1 7 6 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 580699662625 0 1 7 6 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 524868408865 0 1 7 6 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 11477034030625 0 1 7 6 3 2 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 186325149417505 0 1 7 6 5 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_201 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r1_5 : G.red 1 5) (b4_8 : G.blue 4 8) (b5_9 : G.blue 5 9) (r7_10 : G.red 7 10) (b5_6 : G.blue 5 6) (r2_7 : G.red 2 7) (b4_9 : G.blue 4 9) (b3_4 : G.blue 3 4) (b0_7 : G.blue 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e21 G with r2_5|b2_5
    · rcases e24 G with r2_8|b2_8
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e18 G with r1_10|b1_10
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 123146748594465 0 1 5 4 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 109368204855585 0 1 10 7 6 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e11 G with r1_3|b1_3
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 70885834766625 0 1 3 11 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 115450989007905 0 1 5 2 3 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 127557676599585 0 1 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169889416609825 0 1 8 4 5 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e26 G with r2_10|b2_10
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 115450989007905 0 1 5 2 3 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 126462459939105 0 1 10 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 169906306035745 0 1 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169904684019745 0 1 3 6 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 111534546629665 0 1 3 2 10 11 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e59 G with r9_11|b9_11
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 111052942739745 0 1 5 4 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e32 G with r3_8|b3_8
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 123146748594465 0 1 5 4 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 141244448658465 0 1 5 2 3 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 88403315296545 0 1 5 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 74176929267745 0 1 10 11 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111259668481825 0 1 9 4 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 129968554442785 0 1 9 8 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e41 G with r4_11|b4_11
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 94560016664865 0 1 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 234768136225 0 1 9 5 4 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 74176929267745 0 1 10 11 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 74039490445345 0 1 10 11 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 226182522145 0 1 9 8 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 226182391585 0 1 9 8 4 3 2 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_5 b5_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e16 G with r1_8|b1_8
    · rcases e46 G with r5_10|b5_10
      · rcases e24 G with r2_8|b2_8
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 92361278383905 0 1 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e26 G with r2_10|b2_10
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 129743717697825 0 1 5 4 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e32 G with r3_8|b3_8
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 4914888575265 0 1 5 10 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 94588068202785 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 92938800490785 0 1 5 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 94573149833505 0 1 8 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · exact Or.inr (fast10 132150389527585 0 1 9 2 3 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · rcases e40 G with r4_10|b4_10
                  · rcases e22 G with r2_6|b2_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 111566073891105 0 1 5 4 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 6004501907745 0 1 5 4 10 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 162729166079760 1 5 4 10 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_1 G r1_11))
                            · exact Or.inr (fast10 53075755098145 0 1 11 9 8 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 141221366678305 0 1 2 3 4 5 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 234768136225 0 1 9 5 4 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 148660243812385 0 1 9 8 3 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 148643063813665 0 1 9 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 226182522145 0 1 9 8 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 148660250017825 0 1 9 8 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
    · rcases e26 G with r2_10|b2_10
      · rcases e40 G with r4_10|b4_10
        · rcases e25 G with r2_9|b2_9
          · rcases e22 G with r2_6|b2_6
            · rcases e46 G with r5_10|b5_10
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 5499289638945 0 1 5 4 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 128668633696545 0 1 5 4 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e34 G with r3_10|b3_10
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 4834390640400 1 5 4 10 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_1 G r1_7))
                        · exact Or.inr (fast10 88468617797665 0 1 7 6 11 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                      · exact Or.inr (fast10 148724668260385 0 1 8 9 4 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 141028086867745 0 1 8 9 4 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 148724674527265 0 1 8 9 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 290603825185 0 1 8 9 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 290607031585 0 1 8 9 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 148724673544225 0 1 8 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 148449790285345 0 1 8 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_202 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r1_5 : G.red 1 5) (b4_8 : G.blue 4 8) (b5_9 : G.blue 5 9) (r7_10 : G.red 7 10) (b5_6 : G.blue 5 6) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · rcases e32 G with r3_8|b3_8
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 6628480157985 0 1 5 4 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e9 G with r0_11|b0_11
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 148803440381985 0 1 5 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
          · rcases e14 G with r1_6|b1_6
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 167155835626785 0 1 5 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 128669754362145 0 1 6 7 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e34 G with r3_10|b3_10
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 167496258711585 0 1 6 7 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 167127751340625 0 2 3 5 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_1 G r1_5) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 75866461057665 0 2 3 11 10 4 5 1 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 225928640545 0 1 9 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 151076887732480 2 3 5 6 7 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4))
                  · exact Or.inr (fast10 74103914963200 2 3 10 11 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
            · rcases e47 G with r5_11|b5_11
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 76373111638305 0 1 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                · rcases e6 G with r0_8|b0_8
                  · rcases e40 G with r4_10|b4_10
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 6087700119585 0 1 5 4 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 163853005781025 0 1 5 4 10 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e18 G with r1_10|b1_10
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 6004367726625 0 1 5 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 59403697228065 0 1 11 5 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 78067629699585 0 2 3 11 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 53191466570785 0 1 11 2 3 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 169758619367440 1 6 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 169737163405345 0 1 6 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 75868033554465 0 1 5 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 167155835626785 0 1 5 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 76456444035105 0 1 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 7724653105185 0 1 5 4 3 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 60501207831585 0 1 11 2 3 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 113269179174945 0 1 5 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 95284697170960 1 6 7 2 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 109212435777825 0 1 10 8 9 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 3713440970785 0 1 10 4 5 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 225928640545 0 1 9 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 131980055556705 0 2 3 4 5 1 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 76075044861985 0 1 9 11 10 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 11477285692705 0 1 6 7 2 3 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 186230628701200 1 6 7 2 3 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 663090464545 0 1 6 5 4 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e33 G with r3_9|b3_9
                · rcases e8 G with r0_10|b0_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 98371934380065 0 1 5 4 11 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e26 G with r2_10|b2_10
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 9238478084385 0 1 5 4 3 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e58 G with r9_10|b9_10
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 10475428668705 0 1 5 4 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 163861595715105 0 1 5 4 10 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 167424099889665 0 2 3 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 92877214654720 2 3 4 10 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                              · exact Or.inr (fast10 151321134388240 1 6 7 2 3 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                            · exact Or.inr (fast10 141464184443920 1 6 7 2 3 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 111777370604560 1 6 7 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 130430415688720 1 6 7 2 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_1 G b1_9))
                  · exact Or.inr (fast10 169832729608225 0 1 6 7 4 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e8 G with r0_10|b0_10
                  · rcases e40 G with r4_10|b4_10
                    · rcases e6 G with r0_8|b0_8
                      · rcases e26 G with r2_10|b2_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 6087700119585 0 1 5 4 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 163861595715105 0 1 5 4 10 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 167134364120145 0 8 3 2 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_3 G r3_8) (r3_2 G) (r2_1 G r1_2) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 105852060578320 1 2 3 9 8 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6))
                        · exact Or.inr (fast10 111777370604560 1 6 7 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 663090464545 0 1 6 5 4 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 129968554451200 2 3 9 8 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_2 G b2_7))
                  · exact Or.inr (fast10 169806959502625 0 1 6 7 2 3 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e46 G with r5_10|b5_10
          · rcases e27 G with r2_11|b2_11
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 141106858981665 0 1 5 4 9 8 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e34 G with r3_10|b3_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 127977143703585 0 1 5 10 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 4914888609825 0 1 5 10 7 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 148459842984225 0 1 5 4 3 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 148796457629985 0 1 3 8 9 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 127544794847265 0 1 5 10 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 176130321901345 0 1 9 5 4 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 186025608742945 0 1 9 4 5 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 176541468681505 0 1 6 7 2 3 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_9 b9_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176541787436065 0 1 3 2 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186025318319905 0 1 9 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176147470289185 0 1 9 8 4 5 6 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 186042540163105 0 1 9 8 4 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e4 G with r0_6|b0_6
      · rcases e41 G with r4_11|b4_11
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 95659813527585 0 1 5 4 11 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
          · rcases e19 G with r1_11|b1_11
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 78436991250945 0 2 3 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 74039490453760 2 3 10 11 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 185956601988880 1 9 5 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e19 G with r1_11|b1_11
          · rcases e26 G with r2_10|b2_10
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 8065952028705 0 1 5 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
              · rcases e46 G with r5_10|b5_10
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 129743717697825 0 1 5 4 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 7698883302945 0 1 5 4 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 131980053472545 0 1 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 127544794843425 0 1 5 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e2 G with r0_4|b0_4
                              · rcases e58 G with r9_10|b9_10
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 92947390424865 0 1 5 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 7698883171905 0 4 5 1 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 92361530042145 0 1 5 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 59953599497505 0 1 11 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                              · rcases e3 G with r0_5|b0_5
                                                · rcases e30 G with r3_6|b3_6
                                                  · exact Or.inl (fast9 60474843021345 0 1 11 3 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                  · rcases e48 G with r6_8|b6_8
                                                    · exact Or.inl (fast9 59414295889185 0 1 11 3 2 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                                    · rcases e40 G with r4_10|b4_10
                                                      · rcases e24 G with r2_8|b2_8
                                                        · exact Or.inl (fast9 163853005784865 0 1 5 4 10 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                        · rcases e33 G with r3_9|b3_9
                                                          · exact Or.inl (fast9 6085972096545 0 1 5 4 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e21 G with r2_5|b2_5
                                                            · exact Or.inl (fast9 113251999306785 0 1 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                            · rcases e34 G with r3_10|b3_10
                                                              · rcases e7 G with r0_9|b0_9
                                                                · rcases e50 G with r6_10|b6_10
                                                                  · rcases e53 G with r7_9|b7_9
                                                                    · exact Or.inl (fast9 6087951777825 0 1 5 4 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                                    · rcases e52 G with r7_8|b7_8
                                                                      · exact Or.inl (fast9 6152376287265 0 1 5 4 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                                      · exact Or.inr (fast10 106281235194640 1 3 2 5 4 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                                                                  · exact Or.inr (fast10 113975685882640 1 3 2 5 4 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_1 G b1_9))
                                                                · exact Or.inr (fast10 727868388385 0 1 3 2 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                              · exact Or.inr (fast10 74185517113600 2 3 10 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                                                      · exact Or.inr (fast10 113938060026640 1 3 2 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_1 G b1_9))
                                                · exact Or.inr (fast10 654540485665 0 1 3 2 6 7 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 176267763069985 0 1 3 2 9 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 169601687495440 1 3 2 9 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 509650220065 0 1 3 2 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148862112375040 2 3 8 4 5 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                              · exact Or.inr (fast10 225361679905 0 1 9 8 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 169532962657825 0 1 9 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 251093358625 0 1 9 4 5 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 113540304544000 2 3 8 9 4 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_2 G b2_7))
            · rcases e14 G with r1_6|b1_6
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 75868039819905 0 2 3 11 10 7 6 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6) r1_5 (r5_0 G r0_5))
                · exact Or.inr (fast10 225362662945 0 1 9 8 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 95283886458640 1 6 5 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 176073921348880 1 9 8 3 2 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_1 G b1_11))
      · exact Or.inr (fast10 234516477985 0 1 9 5 4 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 225609885985 0 1 9 8 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))

theorem b910_203 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r1_5 : G.red 1 5) (b4_8 : G.blue 4 8) (b5_9 : G.blue 5 9) (b7_10 : G.blue 7 10) (r5_11 : G.red 5 11) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · exact Or.inl (fast9 148803440381985 0 1 5 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 76373111642145 0 1 5 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
    · rcases e30 G with r3_6|b3_6
      · rcases e27 G with r2_11|b2_11
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 140738934634785 0 1 5 4 7 6 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 57610409644545 0 2 11 10 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 75894088568865 0 1 5 11 10 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
              · rcases e4 G with r0_6|b0_6
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 76373245857825 0 1 5 11 10 8 9 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_0 G r0_3))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 75868603967265 0 1 5 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 148435230550305 0 1 5 7 6 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 131980053468705 0 1 5 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 131980922476065 0 1 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 78434695940385 0 1 5 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e2 G with r0_4|b0_4
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 131980053341505 0 4 5 1 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 78718163772705 0 1 5 11 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 167814847873825 0 1 2 3 4 5 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 131980120315425 0 1 5 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e26 G with r2_10|b2_10
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 111068008449825 0 1 5 8 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_0 G r0_6))
                                            · exact Or.inr (fast10 507684493345 0 1 7 6 5 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_0 G b0_4))
                                          · exact Or.inr (fast10 113594168154145 0 1 7 6 9 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                                    · exact Or.inr (fast10 169875359552545 0 1 7 2 3 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 186025778762785 0 1 9 2 3 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 148459842984225 0 1 5 4 3 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (fast10 251092375585 0 1 9 5 4 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e42 G with r5_6|b5_6
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 111068008449825 0 1 5 8 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 250527381025 0 1 9 6 7 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 251665994785 0 1 9 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 57837372339745 0 1 11 10 7 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e10 G with r1_2|b1_2
                        · rcases e19 G with r1_11|b1_11
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 94588073755425 0 1 2 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 123147005805345 0 1 2 3 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 74394580230400 2 3 10 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 123146468942625 0 1 2 7 6 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 185956601988880 1 9 5 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 113903941988865 0 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 93047909528080 1 2 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_1 G b1_9))
                          · exact Or.inr (fast10 6186490938145 0 1 2 3 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 75892226295585 0 1 5 11 10 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 7922218853665 0 1 9 8 2 3 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e9 G with r0_11|b0_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 75892226295585 0 1 5 11 10 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 7922218853665 0 1 9 8 2 3 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (fast10 186025318319905 0 1 9 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 57795093878305 0 1 11 10 3 2 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_0 G b0_4))
                · rcases e41 G with r4_11|b4_11
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 94588068202785 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 87962946934305 0 1 5 4 11 2 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                      · exact Or.inr (fast10 234516477985 0 1 9 5 4 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e16 G with r1_8|b1_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 92371868420385 0 1 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 132150137869345 0 1 9 2 3 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 132231747469345 0 1 8 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 132287576814625 0 1 3 2 9 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · rcases e5 G with r0_7|b0_7
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 75894625431585 0 1 5 11 10 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_0 G r0_7))
            · exact Or.inr (fast10 186107498471680 2 3 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e16 G with r1_8|b1_8
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 92371868420385 0 1 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 150841940338465 0 1 9 5 4 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 76373111638305 0 1 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 75892192741665 0 1 5 11 10 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 186051662782720 2 3 9 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e5 G with r0_7|b0_7
        · rcases e21 G with r2_5|b2_5
          · rcases e57 G with r8_11|b8_11
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 76375661740065 0 1 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 105585734341665 0 1 5 2 3 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 106135355937825 0 1 5 2 3 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 88467739805985 0 1 5 4 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 113902537212705 0 1 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 95685831574305 0 1 2 3 11 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 113286477841185 0 1 2 5 4 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 91276652746785 0 1 10 8 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 123147858092865 0 3 2 1 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 74386243059745 0 1 10 11 6 7 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 74354601256225 0 1 10 11 2 3 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 128668633696545 0 1 5 4 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 8385480639265 0 1 2 3 6 7 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 186300196471585 0 1 2 3 6 7 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 91276653979425 0 1 10 8 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 167333906240545 0 1 9 2 3 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e20 G with r2_4|b2_4
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 148459845096225 0 1 2 4 5 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · exact Or.inr (fast10 74387095355425 0 1 10 11 4 5 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 3986897266465 0 1 10 7 6 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 149122959622945 0 1 2 3 6 7 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 111769067987200 2 3 6 7 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9))
          · rcases e41 G with r4_11|b4_11
            · rcases e57 G with r8_11|b8_11
              · rcases e18 G with r1_10|b1_10
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 88470289907745 0 1 5 4 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 88467739805985 0 1 5 4 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 95140239900705 0 1 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 123147855881505 0 1 5 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 123147858096705 0 2 3 1 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 97892877729825 0 1 5 4 11 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 97890898044705 0 1 5 4 11 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                                          · rcases e3 G with r0_5|b0_5
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 87962913380385 0 1 5 4 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                              · rcases e7 G with r0_9|b0_9
                                                · rcases e37 G with r4_7|b4_7
                                                  · exact Or.inl (fast9 123146748594465 0 1 5 4 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e28 G with r3_4|b3_4
                                                    · exact Or.inl (fast9 115964120420385 0 1 5 4 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                    · rcases e4 G with r0_6|b0_6
                                                      · rcases e43 G with r5_7|b5_7
                                                        · exact Or.inl (fast9 115965277765665 0 1 5 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                        · rcases e6 G with r0_8|b0_8
                                                          · rcases e27 G with r2_11|b2_11
                                                            · rcases e31 G with r3_7|b3_7
                                                              · exact Or.inl (fast9 87963232138785 0 1 5 4 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                              · rcases e29 G with r3_5|b3_5
                                                                · exact Or.inl (fast9 115964120155425 0 1 5 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                · rcases e32 G with r3_8|b3_8
                                                                  · exact Or.inl (fast9 88613768689185 0 1 5 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e55 G with r7_11|b7_11
                                                                    · rcases e22 G with r2_6|b2_6
                                                                      · exact Or.inl (fast9 87963483793185 0 1 5 4 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                                      · rcases e40 G with r4_10|b4_10
                                                                        · exact Or.inl (fast9 146741856045345 0 1 5 4 10 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                                        · rcases e14 G with r1_6|b1_6
                                                                          · exact Or.inl (fast9 70371300946545 0 2 3 11 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                                                                          · exact Or.inr (fast10 9159460725520 1 3 2 8 9 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                                                    · rcases e26 G with r2_10|b2_10
                                                                      · exact Or.inl (fast9 96310350054945 0 1 5 4 11 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                                      · exact Or.inr (fast10 93086444692240 1 3 2 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                                                            · exact Or.inr (fast10 76593770275600 1 3 2 11 10 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                                                          · exact Or.inr (fast10 663444861985 0 1 3 2 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 517986399265 0 1 3 2 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 728120046625 0 1 3 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 654825567265 0 1 3 2 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 444686021665 0 1 3 2 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 186232052392720 1 3 2 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 167814946431760 1 3 2 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                                · exact Or.inr (fast10 11478709384225 0 1 3 2 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 76383370420480 2 3 6 11 10 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                      · exact Or.inr (fast10 186025894085665 0 1 9 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 11147995805200 1 9 8 4 5 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_1 G b1_10))
              · exact Or.inr (fast10 111769067987200 2 3 6 7 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9))
            · exact Or.inr (fast10 111704644460800 2 3 6 7 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
        · rcases e24 G with r2_8|b2_8
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 94588068206625 0 1 5 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · rcases e42 G with r5_6|b5_6
              · rcases e16 G with r1_8|b1_8
                · rcases e34 G with r3_10|b3_10
                  · rcases e8 G with r0_10|b0_10
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 443794102305 0 1 5 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 10265042126625 0 1 5 6 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 9922786920225 0 1 5 6 7 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 129755265979425 0 1 8 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 167333906240545 0 1 9 2 3 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · exact Or.inr (fast10 226180302625 0 1 9 8 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 169737702622465 0 7 6 3 2 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 129951366403105 0 1 9 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 428042651425 0 1 8 4 5 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 113284060829985 0 1 5 4 3 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e27 G with r2_11|b2_11
                  · rcases e16 G with r1_8|b1_8
                    · rcases e8 G with r0_10|b0_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 75892081111665 0 2 3 11 10 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 167333906240545 0 1 9 2 3 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 11203832599585 0 1 9 2 3 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 428042651425 0 1 8 4 5 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 150841940338465 0 1 9 5 4 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
          · exact Or.inr (fast10 234768140065 0 1 9 5 4 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_204 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r1_5 : G.red 1 5) (b4_8 : G.blue 4 8) (b5_9 : G.blue 5 9) (b7_10 : G.blue 7 10) (r5_11 : G.red 5 11) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · rcases e26 G with r2_10|b2_10
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 75894340192545 0 1 5 11 10 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
      · rcases e19 G with r1_11|b1_11
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 62015037311265 0 1 11 5 4 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 57610661267745 0 1 11 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 78718163768865 0 1 5 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e27 G with r2_11|b2_11
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 76375259089185 0 1 5 11 10 8 9 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 76373111638305 0 1 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 73669583177505 0 1 10 11 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 165506568160545 0 1 5 4 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 92371869526305 0 1 8 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 132369186291745 0 1 8 4 5 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 76074198802465 0 1 9 11 10 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 167568152462625 0 1 5 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 3849456101665 0 1 10 7 6 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 186051662774305 0 1 9 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 148641922984225 0 1 9 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · rcases e9 G with r0_11|b0_11
                · rcases e40 G with r4_10|b4_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 128668633696545 0 1 5 4 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 59375930902305 0 1 11 5 4 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 132175911780385 0 1 9 5 4 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 7921614760225 0 1 9 8 6 7 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 186051662774305 0 1 9 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 76373111638305 0 1 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 57794531663905 0 1 11 10 7 6 4 5 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_0 G b0_3))
    · exact Or.inr (fast10 9004235729185 0 1 9 5 4 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
  · rcases e48 G with r6_8|b6_8
    · rcases e42 G with r5_6|b5_6
      · exact Or.inl (fast9 129763917203745 0 1 5 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · exact Or.inr (fast10 225609885985 0 1 9 8 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 234197723425 0 1 9 5 4 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))

theorem b910_205 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r1_5 : G.red 1 5) (b4_8 : G.blue 4 8) (b5_9 : G.blue 5 9) (b7_10 : G.blue 7 10) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e22 G with r2_6|b2_6
    · rcases e11 G with r1_3|b1_3
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 76375406948385 0 1 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
        · rcases e8 G with r0_10|b0_10
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 10411006374465 0 2 3 1 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 76373259466785 0 1 3 11 10 8 9 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_0 G r0_6))
              · rcases e29 G with r3_5|b3_5
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 75894085400865 0 1 3 11 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 76373242689825 0 1 3 11 10 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e6 G with r0_8|b0_8
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 131981744550945 0 1 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 113249852086305 0 1 5 4 3 11 10 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_0 G r0_6))
                            · rcases e31 G with r3_7|b3_7
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 87962946922785 0 1 5 4 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 10412410037025 0 1 2 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 74395399094800 1 2 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                                    · exact Or.inr (fast10 169558137053440 2 3 9 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                                  · exact Or.inr (fast10 132149248567585 0 1 9 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 169832477958400 2 3 7 6 4 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_2 G b2_10))
                        · exact Or.inr (fast10 129992898445345 0 1 9 6 7 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 75894622271265 0 1 3 11 10 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 150841943544865 0 1 9 2 3 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 95221442617600 2 3 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 76593883521280 2 3 5 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 75894085400865 0 1 3 11 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · exact Or.inr (fast10 169549580664865 0 1 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e25 G with r2_9|b2_9
        · rcases e23 G with r2_7|b2_7
          · rcases e30 G with r3_6|b3_6
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 6004518684705 0 1 5 4 10 8 9 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_0 G r0_6))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 111276562870785 0 2 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e48 G with r6_8|b6_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 113284211561505 0 1 5 2 3 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                    · exact Or.inr (fast10 445222761505 0 1 3 2 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 150859207278625 0 1 9 8 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
            · exact Or.inr (fast10 111777655824400 1 3 6 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 111777605493520 1 3 2 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
        · rcases e8 G with r0_10|b0_10
          · rcases e19 G with r1_11|b1_11
            · rcases e5 G with r0_7|b0_7
              · rcases e30 G with r3_6|b3_6
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 63189253373985 0 1 11 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 150633197106465 0 1 5 4 2 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 62708502254625 0 1 11 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 113977700131600 1 3 2 4 5 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 76555235107600 1 3 2 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_1 G b1_9))
                · exact Or.inr (fast10 111777655824400 1 3 6 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 111068008445985 0 1 5 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                · exact Or.inr (fast10 372210414625 0 1 3 2 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 186094613570320 1 3 2 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 11341270561825 0 1 3 2 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
    · rcases e28 G with r3_4|b3_4
      · rcases e33 G with r3_9|b3_9
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167568152481825 0 1 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e16 G with r1_8|b1_8
            · rcases e20 G with r2_4|b2_4
              · rcases e34 G with r3_10|b3_10
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 290069041185 0 1 8 9 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 515550504225 0 1 5 4 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · exact Or.inr (fast10 186051662774305 0 1 9 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186023728744225 0 1 9 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186025892972065 0 1 9 5 4 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186107498463265 0 1 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 132167323951360 2 3 9 8 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
      · exact Or.inr (fast10 132304762773760 2 3 4 8 9 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
  · exact Or.inr (fast10 132167323942945 0 1 9 8 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_206 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (r5_6 : G.red 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 8827856685345 0 1 4 5 6 7 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 62708507746560 2 3 11 4 5 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10))
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 75894094836225 0 2 3 11 10 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
      · rcases e23 G with r2_7|b2_7
        · rcases e54 G with r7_10|b7_10
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 75868039361025 0 2 3 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e39 G with r4_9|b4_9
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 10138108043520 2 3 9 4 5 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 53139893264640 2 3 11 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 57608556192000 2 3 11 10 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_2 G r2_6))
                    · exact Or.inr (fast10 141179931415585 0 1 6 2 3 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · rcases e24 G with r2_8|b2_8
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 131980641788160 2 7 6 5 4 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 57214710063360 2 3 11 10 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 57829424636160 2 3 11 10 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e55 G with r7_11|b7_11
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 61612470247680 2 3 11 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 76447733528865 0 1 3 11 10 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 57610419052800 2 3 11 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 109441940739105 0 1 10 2 3 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 132393172223265 0 1 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 132393524539905 0 2 3 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · exact Or.inr (fast10 370250582305 0 1 7 6 9 8 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
                                          · exact Or.inr (fast10 130330788508705 0 1 3 2 5 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 167126899512865 0 1 6 7 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 130403802821665 0 1 3 2 5 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 150858421829665 0 1 9 8 4 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                          · exact Or.inr (fast10 151003595210785 0 1 6 7 9 8 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e57 G with r8_11|b8_11
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 73703618533665 0 1 10 11 3 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 131955437889825 0 1 8 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 111632965443840 2 3 6 5 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                                  · exact Or.inr (fast10 150920866784545 0 1 8 9 2 3 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 131955437889825 0 1 8 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 167157530898945 0 2 3 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 74174096054305 0 1 10 11 4 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                                    · exact Or.inr (fast10 186259849037185 0 5 4 3 2 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 74219618920225 0 1 10 11 4 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 73703618533665 0 1 10 11 3 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 74101081868065 0 1 10 11 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 130103954671905 0 1 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 148846448035105 0 1 6 3 2 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 516279588385 0 1 7 6 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                · rcases e29 G with r3_5|b3_5
                  · rcases e30 G with r3_6|b3_6
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 8351115129345 0 2 3 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e55 G with r7_11|b7_11
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 151004393775360 2 3 6 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 150660796719360 2 3 6 5 4 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 131955437889825 0 1 8 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 131943094040865 0 1 3 5 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 10477123940865 0 2 3 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169758590252065 0 1 3 2 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 148867872535585 0 1 3 2 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 76519148054305 0 1 4 11 10 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 654255023905 0 1 4 6 7 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e28 G with r3_4|b3_4
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 167157531091200 2 3 4 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                              · exact Or.inr (fast10 123872849692705 0 1 5 4 6 7 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 88687904192545 0 1 6 7 11 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 95283852900385 0 1 5 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 151141311586560 2 3 5 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                      · exact Or.inr (fast10 141244355921185 0 1 6 3 2 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e18 G with r1_10|b1_10
                      · rcases e5 G with r0_7|b0_7
                        · rcases e58 G with r9_10|b9_10
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 3301092774945 0 1 10 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 126806225094945 0 1 10 8 9 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 71095439161360 1 6 7 11 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 76308694669345 0 1 4 11 10 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 509645178145 0 1 5 3 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 74109671544865 0 1 10 11 4 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                    · exact Or.inr (fast10 443801638945 0 1 4 6 7 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
          · rcases e6 G with r0_8|b0_8
            · rcases e57 G with r8_11|b8_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 70391956058625 0 2 3 11 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 150664856674560 2 3 4 5 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 53139893264640 2 3 11 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 52817484072225 0 1 11 3 2 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 148472797213185 0 2 3 6 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 74257669313025 0 2 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 151068010901760 2 5 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 131981207692065 0 1 2 7 6 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 148779288838945 0 1 2 3 9 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 141082220914465 0 1 6 7 9 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 370502371105 0 1 6 7 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 151068010901760 2 5 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10))
                            · exact Or.inr (fast10 148641933770785 0 1 9 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 111051809458465 0 1 6 7 10 11 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 94783362629665 0 1 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 76529457627265 0 5 4 11 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e33 G with r3_9|b3_9
          · rcases e58 G with r9_10|b9_10
            · rcases e57 G with r8_11|b8_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 298089787905 0 2 3 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 10477124133120 2 3 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 111357915574785 0 2 3 9 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 75907228250625 0 2 3 11 10 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 663155328385 0 5 4 3 2 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 92361563994145 0 1 5 10 11 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e29 G with r3_5|b3_5
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 150784580808960 2 9 8 7 6 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10))
                  · exact Or.inr (fast10 141181005137185 0 1 6 7 2 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 141464183460880 1 6 7 2 3 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
            · rcases e28 G with r3_4|b3_4
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 150642561020160 2 8 7 6 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10))
                · exact Or.inr (fast10 76311269935120 1 5 4 11 10 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_1 G b1_6))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 74111959192065 0 2 10 11 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 92567719278625 0 1 9 10 11 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e16 G with r1_8|b1_8
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 129756414642465 0 1 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 76555479128080 1 5 4 11 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_1 G b1_9))
            · exact Or.inr (fast10 289787172385 0 1 8 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
end WildCycles.Offset
