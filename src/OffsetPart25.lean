import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_519 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (_r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (r5_9 : G.red 5 9) (b2_7 : G.blue 2 7) (b7_10 : G.blue 7 10) (b1_6 : G.blue 1 6) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e3 G with r0_5|b0_5
    · rcases e38 G with r4_8|b4_8
      · rcases e58 G with r9_10|b9_10
        · rcases e27 G with r2_11|b2_11
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150976694806305 0 1 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 362766630945 0 1 4 8 9 6 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 105913903187745 0 1 4 8 9 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                · exact Or.inr (fast10 134729953207585 0 1 6 7 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 362766630945 0 1 4 8 9 6 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
            · rcases e25 G with r2_9|b2_9
              · rcases e42 G with r5_6|b5_6
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 507688353825 0 1 7 6 4 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 360921130785 0 1 4 8 9 3 2 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_0 G r0_5))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 413735814945 0 1 4 6 7 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                      · exact Or.inr (fast10 113905267397665 0 1 6 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 76278628845345 0 1 4 11 10 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                  · exact Or.inr (fast10 113251900037665 0 1 6 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 113903656786465 0 1 6 7 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · exact Or.inr (fast10 148868985559585 0 1 6 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e20 G with r2_4|b2_4
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 414591439905 0 1 4 2 3 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 287856559905 0 1 8 9 6 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
            · exact Or.inr (fast10 148448570808865 0 1 8 4 5 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e13 G with r1_5|b1_5
          · rcases e6 G with r0_8|b0_8
            · rcases e21 G with r2_5|b2_5
              · rcases e58 G with r9_10|b9_10
                · rcases e47 G with r5_11|b5_11
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 588483098145 0 1 4 6 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 150635832243745 0 1 6 5 4 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · exact Or.inr (fast10 140760095037985 0 1 6 7 8 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148868985559585 0 1 6 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 94589198797345 0 1 6 7 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
            · exact Or.inr (fast10 111094748772385 0 1 6 7 10 11 3 2 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 131982737827105 0 1 5 4 2 3 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_0 G b0_7))
    · rcases e39 G with r4_9|b4_9
      · rcases e20 G with r2_4|b2_4
        · rcases e44 G with r5_8|b5_8
          · rcases e40 G with r4_10|b4_10
            · rcases e7 G with r0_9|b0_9
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 92977460639265 0 1 4 10 11 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 619356452385 0 1 7 6 4 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 654251876385 0 1 4 6 7 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 149052549453345 0 1 4 5 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158909501494305 0 1 4 2 3 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 620744627745 0 1 4 5 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 620745868065 0 1 2 3 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 151114135852065 0 1 4 2 3 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e25 G with r2_9|b2_9
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 579978089505 0 1 4 2 3 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 3951377540385 0 1 10 4 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e58 G with r9_10|b9_10
                                                · rcases e37 G with r4_7|b4_7
                                                  · rcases e50 G with r6_10|b6_10
                                                    · exact Or.inl (fast9 149053991297280 2 3 5 4 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                                    · rcases e51 G with r6_11|b6_11
                                                      · exact Or.inl (fast9 132561316880640 2 3 5 4 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                                                      · rcases e42 G with r5_6|b5_6
                                                        · exact Or.inl (fast9 620746724385 0 1 4 2 3 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                        · exact Or.inr (fast10 94590373741345 0 1 2 3 11 10 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 94590223336225 0 1 2 3 11 10 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 95075979772705 0 1 2 3 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 148461192823585 0 1 2 3 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 183988933138465 0 1 6 7 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 129743507260705 0 1 6 7 2 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 113285192549665 0 1 6 7 2 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 146742976748065 0 1 6 7 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 131942530508065 0 1 6 7 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 131981184623905 0 1 6 7 2 3 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
        · exact Or.inr (fast10 111051809585185 0 1 6 7 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 95138955722785 0 1 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 148732083477025 0 1 6 9 8 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_520 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (b5_9 : G.blue 5 9) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e8 G with r0_10|b0_10
    · rcases e54 G with r7_10|b7_10
      · exact Or.inl (fast9 10104028415265 0 1 9 3 2 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 151075474854945 0 1 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e28 G with r3_4|b3_4
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 151066952036385 0 1 4 6 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e13 G with r1_5|b1_5
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 150633214002465 0 1 5 3 2 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e21 G with r2_5|b2_5
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 151066884928545 0 1 4 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 111639088361505 0 1 5 4 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 150839258203425 0 1 9 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 150633148872225 0 1 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 111713232289825 0 1 6 7 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 148724673544705 0 2 8 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 150633965778465 0 1 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 95138702428705 0 1 7 6 11 10 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 150839257089825 0 1 9 3 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 167424103025185 0 1 5 9 8 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · exact Or.inr (fast10 167570838925825 0 2 3 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
    · rcases e14 G with r1_6|b1_6
      · rcases e54 G with r7_10|b7_10
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 94783352152320 2 3 9 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
          · rcases e28 G with r3_4|b3_4
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167333905907745 0 1 9 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 111051799099425 0 1 6 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                · rcases e22 G with r2_6|b2_6
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 93012657987600 1 6 7 10 11 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 93012650649360 1 6 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 130362259963920 1 4 5 6 7 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_1 G r1_9))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 111704633667600 1 4 6 7 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 169687839158785 0 2 3 8 9 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 95138954740225 0 2 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 169769325310465 0 2 3 4 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e28 G with r3_4|b3_4
          · rcases e57 G with r8_11|b8_11
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 132310913663760 1 4 2 3 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 130395212497680 1 4 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 130395210401040 1 4 5 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e30 G with r3_6|b3_6
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74101071378465 0 1 10 11 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 123799261570320 1 4 6 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 141180994670625 0 1 6 7 3 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 132310813458465 0 1 6 3 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                · exact Or.inr (fast10 3743069542945 0 1 10 4 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 88186282401825 0 1 9 8 11 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · exact Or.inr (fast10 169759663993345 0 2 3 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74101071378465 0 1 10 11 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · exact Or.inr (fast10 3669919570465 0 1 10 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 130395240879120 1 6 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 4979571700225 0 2 3 10 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · rcases e2 G with r0_4|b0_4
              · rcases e50 G with r6_10|b6_10
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 129965794885665 0 1 9 8 6 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_0 G r0_4))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 129949688758305 0 1 9 7 6 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_0 G r0_4))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 92359036069665 0 1 6 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e39 G with r4_9|b4_9
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 57176299767585 0 1 11 10 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 57176299763745 0 1 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 113537595297825 0 1 8 9 3 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                · exact Or.inr (fast10 169614706243105 0 1 8 9 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169696426197505 0 2 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 57755877509665 0 1 11 10 7 6 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
                · rcases e21 G with r2_5|b2_5
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 92565144168225 0 1 9 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 208178595105 0 1 9 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 225352177185 0 1 9 8 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 344730461985 0 1 6 7 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 94764167415585 0 1 9 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 653679425040 1 6 7 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 53145934317345 0 1 11 3 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 75866361653025 0 1 6 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 169614572388865 0 2 8 9 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 92868476219905 0 2 3 10 11 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 26902877985 0 1 6 7 3 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 57764717005345 0 1 11 10 6 7 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                · exact Or.inr (fast10 59736670116385 0 1 11 8 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e37 G with r4_7|b4_7
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 94560301040400 1 5 2 3 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_1 G r1_6))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 131941450474785 0 1 6 5 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                              · exact Or.inr (fast10 7113878313505 0 1 5 6 7 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 11358198772225 0 2 3 8 9 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 9159712387585 0 2 3 8 9 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 434664732705 0 1 7 6 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e39 G with r4_9|b4_9
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 589283292705 0 1 7 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 580699901985 0 1 7 6 3 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 580693612065 0 1 7 6 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 74219015196705 0 1 10 11 3 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 148847259635745 0 1 7 6 3 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 151067723853840 1 6 7 4 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_1 G r1_10))
                                            · rcases e11 G with r1_3|b1_3
                                              · rcases e51 G with r6_11|b6_11
                                                · exact Or.inl (fast9 150772260353040 1 9 3 2 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                                                · exact Or.inr (fast10 169760599048705 0 2 5 4 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 11027736835105 0 1 3 2 5 4 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                                        · rcases e11 G with r1_3|b1_3
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 151067472379920 1 7 6 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                                            · exact Or.inr (fast10 11358198772225 0 2 3 8 9 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 11035789898785 0 1 3 2 5 4 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 132231999128065 0 2 8 9 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 169840780264705 0 7 6 3 2 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169696426197505 0 2 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 74248551926305 0 1 10 11 7 6 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111631376845345 0 1 7 6 10 11 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e31 G with r3_7|b3_7
                · rcases e22 G with r2_6|b2_6
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 653681640720 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 654281164560 1 4 5 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e34 G with r3_10|b3_10
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127462147105 0 1 4 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 590105244705 0 1 4 2 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 132559941035280 1 4 5 6 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 149052615451920 1 4 5 6 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 150634505598480 1 4 5 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 654566376720 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 74248552579105 0 1 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 111703579848720 1 4 5 6 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 186115968624385 0 4 5 9 8 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 111631377498625 0 2 7 6 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 7178242634785 0 1 3 2 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151139949630480 1 4 6 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                                    · exact Or.inr (fast10 94847786156545 0 2 8 9 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 186180513575425 0 2 3 8 9 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 74257139763745 0 1 10 11 7 6 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 92940418036225 0 2 3 10 11 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 7178309743105 0 2 3 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 111631629156865 0 2 6 7 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 111631578837505 0 2 3 7 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 169769325310465 0 2 3 4 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e28 G with r3_4|b3_4
        · rcases e2 G with r0_4|b0_4
          · rcases e21 G with r2_5|b2_5
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 94766172291105 0 1 9 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e32 G with r3_8|b3_8
                · rcases e41 G with r4_11|b4_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 94764167415585 0 1 9 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 148640235078945 0 1 9 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 73693057865505 0 1 10 11 3 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 26651219745 0 1 7 6 3 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 148657509322785 0 1 9 8 3 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 208178595105 0 1 9 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 223479305505 0 1 9 8 2 5 4 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 9239604013345 0 1 6 7 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 3669919570465 0 1 10 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 95147541924385 0 1 6 7 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169759714312225 0 1 6 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e46 G with r5_10|b5_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 148640235078945 0 1 9 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · exact Or.inr (fast10 169759714312225 0 1 6 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 6014084618785 0 1 6 7 10 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 95138954086945 0 1 6 7 11 10 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
          · exact Or.inr (fast10 95138954739745 0 1 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 434923674145 0 1 6 7 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · rcases e4 G with r0_6|b0_6
    · rcases e18 G with r1_10|b1_10
      · rcases e51 G with r6_11|b6_11
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 150634824353040 1 4 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e28 G with r3_4|b3_4
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 151002580926480 1 4 5 3 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_1 G r1_10))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150839374528545 0 1 9 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 169696427180545 0 2 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 167570838925825 0 2 3 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
        · exact Or.inr (fast10 148806276678145 0 2 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 74175436360225 0 1 10 11 7 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
    · exact Or.inr (fast10 148806025019905 0 2 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_521 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b7_8 : G.blue 7 8) (b5_9 : G.blue 5 9) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e37 G with r4_7|b4_7
    · rcases e20 G with r2_4|b2_4
      · rcases e42 G with r5_6|b5_6
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167125891372065 0 1 4 2 3 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 94781464715520 2 3 9 8 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
            · rcases e13 G with r1_5|b1_5
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 9897621472545 0 1 5 3 2 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e2 G with r0_4|b0_4
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 113249835631905 0 1 5 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 371635863585 0 1 5 3 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 208430253345 0 1 9 3 2 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                          · exact Or.inr (fast10 169686161458945 0 7 6 8 9 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 176366797730305 0 2 3 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 654566376720 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 70950017708545 0 2 3 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 169622757345025 0 4 5 9 8 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e22 G with r2_6|b2_6
                · rcases e48 G with r6_8|b6_8
                  · rcases e40 G with r4_10|b4_10
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10338120717345 0 1 4 2 3 9 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_0 G r0_10))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167495252198160 1 4 2 3 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 654566376720 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 169622757213985 0 1 5 9 8 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 76457404936705 0 2 3 11 10 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                  · exact Or.inr (fast10 141035823995425 0 1 5 9 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 176219944425505 0 1 5 9 8 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 76375952208385 0 2 3 11 10 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 167264938962960 1 9 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
        · exact Or.inr (fast10 53367660758305 0 1 11 3 2 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
    · exact Or.inr (fast10 76375801803265 0 2 3 11 10 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
  · rcases e20 G with r2_4|b2_4
    · rcases e3 G with r0_5|b0_5
      · rcases e40 G with r4_10|b4_10
        · rcases e42 G with r5_6|b5_6
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 208181544225 0 1 9 3 2 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
            · exact Or.inr (fast10 76375801803265 0 2 3 11 10 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
          · exact Or.inr (fast10 76375952208385 0 2 3 11 10 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 76457404936705 0 2 3 11 10 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
      · exact Or.inr (fast10 76521127555585 0 2 3 11 10 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
    · exact Or.inr (fast10 59954616213760 2 3 11 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))

theorem b910_522 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (r5_8 : G.red 5 8) (r2_9 : G.red 2 9) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e8 G with r0_10|b0_10
    · exact Or.inl (fast9 10104033656865 0 1 9 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 167265190621200 1 9 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 167265190621440 2 9 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
        · rcases e42 G with r5_6|b5_6
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167333905585185 0 1 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 130396619546880 2 3 5 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
              · rcases e28 G with r3_4|b3_4
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 149054243938560 2 3 4 5 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 10035315163920 1 9 2 3 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_1 G r1_10))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 236332864545 0 1 9 2 3 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 76520868552960 2 3 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 3952535281920 2 3 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                              · exact Or.inr (fast10 97199409306145 0 1 4 5 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 7251321626880 2 3 4 6 7 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                          · exact Or.inr (fast10 111568910221345 0 1 4 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 92978297206800 1 6 7 10 11 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_1 G r1_9))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 636499687440 1 6 7 8 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_1 G r1_9))
                          · exact Or.inr (fast10 88405463767585 0 1 4 5 11 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 134729953203745 0 1 6 7 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e45 G with r5_9|b5_9
                  · rcases e48 G with r6_8|b6_8
                    · rcases e22 G with r2_6|b2_6
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 111670282625280 2 3 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 236332864545 0 1 9 2 3 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 57794531631360 2 3 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 76520868552960 2 3 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 149054242955520 2 3 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 10035314180880 1 9 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_1 G r1_10))
                                        · exact Or.inr (fast10 109212436306465 0 1 10 8 9 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 146741857065505 0 1 4 5 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 113905217258785 0 1 4 3 2 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                              · exact Or.inr (fast10 106135772415265 0 1 4 3 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e46 G with r5_10|b5_10
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 57827562758400 2 3 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 5052327993600 2 3 5 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
                              · exact Or.inr (fast10 111070689851425 0 1 4 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 63772842030625 0 1 11 7 6 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 130041560369185 0 1 4 9 8 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 113286892963105 0 1 4 3 2 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 64360092685345 0 1 11 2 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 3952535281920 2 3 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
            · exact Or.inr (fast10 134142117517345 0 1 4 5 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
  · rcases e32 G with r3_8|b3_8
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 232087114785 0 1 9 2 3 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
      · rcases e47 G with r5_11|b5_11
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150865028600865 0 1 9 2 3 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158535942362145 0 1 9 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 150770623595280 1 9 2 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
              · rcases e31 G with r3_7|b3_7
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 150771697332480 2 9 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 644837832720 1 7 6 4 5 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_1 G r1_9))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 111703567376640 2 3 6 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_2 G r2_9))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 111704389198080 2 3 7 6 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 225352181025 0 1 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 113838164025600 2 3 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 654246635280 1 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 53366952894720 2 3 11 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 244922668065 0 1 9 2 3 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 158837361680640 2 3 7 6 4 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11))
                                            · rcases e28 G with r3_4|b3_4
                                              · rcases e51 G with r6_11|b6_11
                                                · exact Or.inl (fast9 88614644424960 2 3 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                                                · exact Or.inr (fast10 181928526610465 0 1 5 4 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                                              · exact Or.inr (fast10 7260759868705 0 1 4 3 2 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 10331413023265 0 1 5 4 8 9 7 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 225608896545 0 1 9 8 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 132560749666560 2 3 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 207896466465 0 1 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 158468565058320 1 9 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                                          · exact Or.inr (fast10 59890181646625 0 1 11 7 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 7732388407585 0 1 4 5 7 6 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 7732640065825 0 1 4 5 6 7 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 148806025019425 0 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 207895483425 0 1 9 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e46 G with r5_10|b5_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 167263298011920 1 9 2 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 167496266031360 2 3 6 7 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_2 G r2_11))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 130395262951680 2 3 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                    · rcases e21 G with r2_5|b2_5
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 244922668065 0 1 9 2 3 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                                        · rcases e49 G with r6_9|b6_9
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 92979720495360 2 3 5 10 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 76487046078720 2 3 5 11 10 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                                              · rcases e3 G with r0_5|b0_5
                                                · exact Or.inl (fast9 207896466465 0 1 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e58 G with r9_10|b9_10
                                                  · exact Or.inl (fast9 132560749666560 2 3 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · exact Or.inl (fast9 654000402960 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                                    · exact Or.inr (fast10 97263840477985 0 1 2 3 11 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 109515089400865 0 1 10 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 131943983441185 0 1 4 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 59956032193825 0 1 11 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 146237634606625 0 1 4 5 10 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 183987813455905 0 1 4 5 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 183620140767265 0 1 4 5 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                · rcases e45 G with r5_9|b5_9
                  · rcases e24 G with r2_8|b2_8
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 653427762960 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 150847933006080 2 8 9 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 76454817112320 2 3 5 11 10 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 223465727265 0 1 9 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 158480107787280 1 9 8 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                                  · exact Or.inr (fast10 129743540793985 0 2 3 7 6 10 11 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11) b1_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 185819164014625 0 1 4 5 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 6896006432545 0 1 4 9 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e43 G with r5_7|b5_7
                        · rcases e46 G with r5_10|b5_10
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 95210892960000 2 3 6 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 75894656042785 0 1 4 11 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 5525916059425 0 1 4 5 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 185853171427105 0 1 4 5 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186115965548065 0 1 4 9 8 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 8068100495905 0 1 4 5 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · rcases e11 G with r1_3|b1_3
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 435809759265 0 1 3 5 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 637925729040 1 3 2 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                · rcases e34 G with r3_10|b3_10
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 151124417187840 3 8 5 4 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_3 G r3_10))
                    · exact Or.inr (fast10 97201992957985 0 1 4 5 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 637925732385 0 1 3 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 95283853883425 0 1 4 5 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 131943985656385 0 2 3 1 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 95140408655905 0 1 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
    · rcases e43 G with r5_7|b5_7
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 208178598945 0 1 9 2 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
        · rcases e47 G with r5_11|b5_11
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150839343071265 0 1 9 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e22 G with r2_6|b2_6
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 150770623595280 1 9 2 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158535942362145 0 1 9 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 208464659745 0 1 9 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 149053706215680 2 3 5 7 6 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 151115827257600 2 3 5 4 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 74288024920320 2 3 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 208178353185 0 1 9 2 4 5 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 106069642256640 2 3 6 7 5 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                                      · exact Or.inr (fast10 148453833528865 0 1 4 8 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 10267660613665 0 1 4 5 9 8 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_0 G b0_7))
                            · exact Or.inr (fast10 92875983657505 0 1 4 10 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e23 G with r2_7|b2_7
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 588467500065 0 1 6 2 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 111703550342160 1 6 3 2 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_1 G r1_9))
                                · exact Or.inr (fast10 144545413092385 0 1 10 2 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 74039229970465 0 1 10 11 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 111567194593825 0 1 6 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e58 G with r9_10|b9_10
                        · rcases e48 G with r6_8|b6_8
                          · rcases e53 G with r7_9|b7_9
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 151003591614720 2 3 6 7 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 92565292480545 0 1 9 10 11 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                                  · exact Or.inr (fast10 148462423462945 0 1 4 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 186326418936865 0 1 4 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185845500040225 0 1 4 2 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 167635258135585 0 1 4 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                      · exact Or.inr (fast10 11504472773665 0 1 4 2 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e41 G with r4_11|b4_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 95210892960000 2 3 6 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 5526167713825 0 1 4 5 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 75894907697185 0 1 4 11 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e23 G with r2_7|b2_7
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 207927919905 0 1 9 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e58 G with r9_10|b9_10
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 167632629408000 2 3 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 654000399120 1 3 2 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 131943985656385 0 2 3 1 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 95073400494625 0 1 4 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94590753540385 0 1 4 5 11 10 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
      · exact Or.inr (fast10 113285404006945 0 1 4 5 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_523 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (_r5_8 : G.red 5 8) (r2_9 : G.red 2 9) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e38 G with r4_8|b4_8
    · rcases e51 G with r6_11|b6_11
      · exact Or.inl (fast9 93011916038400 2 3 5 10 11 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 5052327993600 2 3 5 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e43 G with r5_7|b5_7
          · rcases e47 G with r5_11|b5_11
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 158555001126945 0 1 9 8 4 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
              · rcases e39 G with r4_9|b4_9
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150840953536545 0 1 9 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 167333627961600 2 3 9 4 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 3952817414400 2 3 10 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e21 G with r2_5|b2_5
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167277793378320 1 9 8 4 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e42 G with r5_6|b5_6
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 53430840664320 2 3 11 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 150840953544960 2 3 9 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e7 G with r0_9|b0_9
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 3952817405985 0 1 10 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e3 G with r0_5|b0_5
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 620745868065 0 1 2 3 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                            · rcases e59 G with r9_11|b9_11
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 620745864225 0 1 3 2 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                · rcases e15 G with r1_7|b1_7
                                                  · exact Or.inl (fast9 619354359585 0 1 7 6 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                  · rcases e49 G with r6_9|b6_9
                                                    · rcases e23 G with r2_7|b2_7
                                                      · exact Or.inl (fast9 207896462625 0 1 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                      · rcases e31 G with r3_7|b3_7
                                                        · exact Or.inl (fast9 207896466465 0 1 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                        · rcases e1 G with r0_3|b0_3
                                                          · exact Or.inl (fast9 207860570145 0 1 9 4 6 7 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                                          · rcases e58 G with r9_10|b9_10
                                                            · rcases e20 G with r2_4|b2_4
                                                              · exact Or.inl (fast9 208433202465 0 1 9 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                              · rcases e13 G with r1_5|b1_5
                                                                · rcases e28 G with r3_4|b3_4
                                                                  · exact Or.inl (fast9 620743775265 0 1 5 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                                  · rcases e48 G with r6_8|b6_8
                                                                    · rcases e6 G with r0_8|b0_8
                                                                      · exact Or.inl (fast9 452987999265 0 1 5 2 3 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 150678022607905 0 1 4 2 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                                                    · exact Or.inr (fast10 185853553103905 0 1 4 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 185819733452065 0 1 5 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                            · rcases e16 G with r1_8|b1_8
                                                              · rcases e24 G with r2_8|b2_8
                                                                · exact Or.inl (fast9 631501181985 0 1 8 2 3 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                                                                · exact Or.inr (fast10 130105984713505 0 1 2 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 181709731558945 0 1 8 9 10 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 167570917311265 0 1 2 3 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 184272971383585 0 1 2 3 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 129743792452225 0 2 3 6 7 10 11 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11) b1_4 (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 62300480361505 0 1 11 2 3 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 150635865663265 0 1 4 5 6 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                              · exact Or.inr (fast10 64362064663585 0 1 11 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 185819734435105 0 1 4 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 183987813452065 0 1 4 5 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 6895436012065 0 1 4 9 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94560017685025 0 1 4 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 129743852902945 0 1 4 5 7 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 111069867776545 0 1 4 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_524 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (r5_8 : G.red 5 8) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e43 G with r5_7|b5_7
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150839374528545 0 1 9 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e28 G with r3_4|b3_4
        · rcases e21 G with r2_5|b2_5
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158535973815585 0 1 9 3 2 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 150770655048720 1 9 3 2 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 223495091745 0 1 9 8 5 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                · rcases e11 G with r1_3|b1_3
                  · rcases e35 G with r3_11|b3_11
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 132559975818000 1 3 2 5 4 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 654282531600 1 3 2 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 95211714781200 1 3 7 6 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 169687715640865 0 1 4 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 148659998360065 0 2 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 144399384213025 0 1 10 8 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 148806020641825 0 1 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 167570837800225 0 1 4 5 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
        · exact Or.inr (fast10 167570833622305 0 1 4 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
    · exact Or.inr (fast10 113903879260705 0 1 4 5 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
  · rcases e20 G with r2_4|b2_4
    · rcases e43 G with r5_7|b5_7
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 654537138960 1 3 2 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_1 G r1_9))
        · exact Or.inr (fast10 148806272300065 0 1 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 113903879260705 0 1 4 5 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
    · exact Or.inr (fast10 148806272484385 0 1 4 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_525 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (b5_8 : G.blue 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e51 G with r6_11|b6_11
    · rcases e31 G with r3_7|b3_7
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 150839374528545 0 1 9 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e25 G with r2_9|b2_9
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 207896466465 0 1 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 207861937185 0 1 9 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e34 G with r3_10|b3_10
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158535973819425 0 1 9 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 74101229625600 2 3 10 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 150770655052560 1 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e53 G with r7_9|b7_9
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 111671418036480 2 3 5 4 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 167263293699600 1 9 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 150908899303680 2 3 7 9 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 149053424083200 2 3 7 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 149054242955520 2 3 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 74150018883840 2 3 10 11 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                                · rcases e7 G with r0_9|b0_9
                                                  · rcases e14 G with r1_6|b1_6
                                                    · exact Or.inl (fast9 149052600901665 0 1 6 4 5 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 111081872230945 0 1 6 7 10 11 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                                  · rcases e23 G with r2_7|b2_7
                                                    · exact Or.inl (fast9 74219542421760 2 3 10 11 6 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_2 G r2_7))
                                                    · exact Or.inr (fast10 74394479560225 0 1 10 11 7 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 150656551946785 0 1 4 5 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 132147658985505 0 1 9 5 4 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 132375191464225 0 1 4 5 8 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 6621384378145 0 1 4 5 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 169760851689505 0 1 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 148730576789760 2 4 5 9 8 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                              · exact Or.inr (fast10 74111011850785 0 1 10 11 7 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 74287457706240 2 3 10 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9))
                            · exact Or.inr (fast10 73702988749345 0 1 10 11 7 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e23 G with r2_7|b2_7
                        · rcases e14 G with r1_6|b1_6
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 130395245072400 1 6 4 5 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 653680661520 1 6 7 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 167276165034000 1 9 8 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 150770655052560 1 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                      · rcases e49 G with r6_9|b6_9
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e28 G with r3_4|b3_4
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 436093339425 0 1 5 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e46 G with r5_10|b5_10
                                                · exact Or.inl (fast9 148640385487905 0 1 9 2 3 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                · rcases e47 G with r5_11|b5_11
                                                  · exact Or.inl (fast9 140943805535265 0 1 9 2 3 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 148640379589665 0 1 9 2 3 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                    · rcases e42 G with r5_6|b5_6
                                                      · rcases e41 G with r4_11|b4_11
                                                        · exact Or.inl (fast9 140943804552225 0 1 9 2 3 5 4 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                                        · rcases e20 G with r2_4|b2_4
                                                          · exact Or.inl (fast9 208463557665 0 1 9 2 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 207610156065 0 1 9 2 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                            · exact Or.inr (fast10 130038728534305 0 1 5 9 8 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 169687839342625 0 1 4 8 9 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 74101078661665 0 1 10 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 148806025019425 0 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 169760851689505 0 1 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169685574693505 0 2 3 8 9 5 4 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 105576608799265 0 1 4 5 8 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 95138954739745 0 1 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 148805857249825 0 1 4 5 9 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169696427180065 0 1 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e24 G with r2_8|b2_8
                  · rcases e59 G with r9_11|b9_11
                    · rcases e14 G with r1_6|b1_6
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 149052584248080 1 6 2 3 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 57827478497040 1 6 11 10 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 151114167309840 1 6 4 5 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 158911155950625 0 1 6 2 3 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 636501910800 1 6 7 8 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_1 G r1_9))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 654752048400 1 6 4 5 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 186113824360225 0 1 4 9 8 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 131964485212705 0 1 4 5 8 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 169760851689505 0 1 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 92360715874945 0 2 3 10 11 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 132375191460385 0 1 4 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 167149931034145 0 1 4 5 8 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
          · rcases e26 G with r2_10|b2_10
            · rcases e49 G with r6_9|b6_9
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167333368710945 0 1 9 3 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e11 G with r1_3|b1_3
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 111050801820705 0 1 3 2 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 93011912893200 1 3 2 10 11 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 130396079531280 1 3 7 6 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 208147137825 0 1 9 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 654787814160 1 3 2 6 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 654282270480 1 3 4 5 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_1 G r1_9))
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 57174745650465 0 1 11 10 2 5 4 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_0 G r0_3))
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 3300805481505 0 1 10 2 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 70574994266145 0 1 9 11 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                                · rcases e42 G with r5_6|b5_6
                                                  · rcases e48 G with r6_8|b6_8
                                                    · exact Or.inl (fast9 223430088225 0 1 9 8 6 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 111568908124225 0 5 4 1 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 169906310152225 0 1 4 5 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169769324184865 0 1 4 5 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 5018541695760 1 3 2 10 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_1 G r1_9))
                                          · exact Or.inr (fast10 92940408170785 0 1 4 10 11 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 131964485212705 0 1 4 5 8 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 169769320006945 0 1 4 3 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 113903879260705 0 1 4 5 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · exact Or.inr (fast10 436631471905 0 1 4 5 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e48 G with r6_8|b6_8
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 208147137825 0 1 9 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 151139986448640 2 3 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                          · exact Or.inr (fast10 113627664888865 0 1 3 2 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169696422802465 0 1 3 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169696312701985 0 1 3 2 9 8 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169760851689505 0 1 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 167562247866145 0 1 4 5 8 9 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
      · exact Or.inr (fast10 129765998828065 0 1 4 5 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e46 G with r5_10|b5_10
      · rcases e31 G with r3_7|b3_7
        · rcases e58 G with r9_10|b9_10
          · rcases e25 G with r2_9|b2_9
            · rcases e28 G with r3_4|b3_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 94781497155840 2 3 9 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167331933606945 0 1 9 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 4606508689185 0 1 9 10 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 5787877843200 2 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 167607396491520 2 7 6 4 5 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                          · exact Or.inr (fast10 140761802958625 0 1 4 5 8 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 129766401444385 0 1 4 5 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 148462680420865 0 2 3 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · rcases e35 G with r3_11|b3_11
              · rcases e11 G with r1_3|b1_3
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 6958811193600 2 3 7 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 7697748014625 0 1 3 7 6 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 9415161046800 1 7 6 4 5 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_1 G r1_9))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 4604328056865 0 1 9 10 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 95138693032225 0 1 7 6 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 150656300288545 0 1 4 5 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 148806272300065 0 1 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 158766154876705 0 1 4 5 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_0 G b0_7))
          · exact Or.inr (fast10 148870701187105 0 1 4 5 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 129765998828065 0 1 4 5 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e52 G with r7_8|b7_8
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 224790024225 0 1 9 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 654819275280 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
            · exact Or.inr (fast10 148436911727425 0 3 2 1 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · rcases e25 G with r2_9|b2_9
          · rcases e31 G with r3_7|b3_7
            · rcases e24 G with r2_8|b2_8
              · rcases e59 G with r9_11|b9_11
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 130330820563200 2 6 4 5 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                  · exact Or.inr (fast10 131964485212705 0 1 4 5 8 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 146744692375585 0 1 4 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 111091598428705 0 1 4 5 10 11 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 129765998828065 0 1 4 5 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 111705392876065 0 1 4 5 10 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
  · exact Or.inr (fast10 129766149786145 0 1 4 5 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))

theorem b910_526 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (b3_9 : G.blue 3 9) (r1_11 : G.red 1 11) (r6_11 : G.red 6 11) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (r5_6 : G.red 5 6) (r2_10 : G.red 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · exact Or.inl (fast9 76519187838480 1 4 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
  · rcases e52 G with r7_8|b7_8
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 167560683325200 1 4 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 113249785976865 0 1 4 5 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 62672236541985 0 1 11 6 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 167126896895760 1 4 6 7 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e41 G with r4_11|b4_11
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 654820131600 1 4 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 130360984880400 1 4 5 3 2 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_1 G r1_9))
                  · exact Or.inr (fast10 11585260364545 0 3 2 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 130041419149825 0 2 3 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 130360984880400 1 4 5 3 2 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_1 G r1_9))
      · rcases e13 G with r1_5|b1_5
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 167127180011280 1 4 5 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 129742510048545 0 1 5 3 2 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 94559133665040 1 4 6 7 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_1 G r1_5))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 167126896895760 1 4 6 7 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                · exact Or.inr (fast10 130040882409985 0 2 3 9 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 167276096808720 1 9 8 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
          · exact Or.inr (fast10 574069437985 0 1 5 4 8 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))

theorem b910_527 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (b3_9 : G.blue 3 9) (r1_11 : G.red 1 11) (r6_11 : G.red 6 11) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (r5_6 : G.red 5 6) (_b2_10 : G.blue 2 10) (r7_8 : G.red 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (fast9 167277255225360 1 9 8 7 6 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 158481162205200 1 9 8 7 6 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_1 G r1_11))
    · rcases e13 G with r1_5|b1_5
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 434925373200 1 4 6 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_1 G r1_5))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 167633986125840 1 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 93013794750480 1 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e2 G with r0_4|b0_4
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 129967187361825 0 1 9 8 7 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 224790147105 0 1 9 8 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 654819275280 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 76375943840545 0 1 2 11 10 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 654818034960 1 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                · exact Or.inr (fast10 4834676865025 0 4 5 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e41 G with r4_11|b4_11
        · rcases e28 G with r3_4|b3_4
          · rcases e38 G with r4_8|b4_8
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 224790024225 0 1 9 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 167277255655440 1 9 8 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                · exact Or.inr (fast10 111703512885025 0 1 5 4 10 11 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
            · exact Or.inr (fast10 167559562557985 0 1 5 4 8 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · exact Or.inr (fast10 167568152484385 0 1 5 4 3 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
        · exact Or.inr (fast10 95146413947425 0 1 5 4 11 10 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))

theorem b910_528 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (b3_9 : G.blue 3 9) (r1_11 : G.red 1 11) (r6_11 : G.red 6 11) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (r5_6 : G.red 5 6) (b2_10 : G.blue 2 10) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 654247622160 1 4 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
    · rcases e41 G with r4_11|b4_11
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 150856438075425 0 1 9 8 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e14 G with r1_6|b1_6
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 148868015734800 1 4 5 3 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_1 G r1_6))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 88613835666960 1 4 5 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 158482017173520 1 9 8 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                · rcases e13 G with r1_5|b1_5
                  · rcases e3 G with r0_5|b0_5
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 129965720358945 0 1 9 8 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 223465723425 0 1 9 8 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e46 G with r5_10|b5_10
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 443800584225 0 1 4 6 7 9 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_0 G r0_5))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 225076334625 0 1 9 8 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 57827445077520 1 4 11 10 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 71022173057040 1 7 6 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 11584337638945 0 1 7 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 435814417185 0 1 2 3 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 71022173057040 1 7 6 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 7177701202465 0 1 7 4 5 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 11366372492065 0 1 2 3 9 8 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169622762893825 0 2 3 9 8 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169759658440705 0 5 4 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 11584872412705 0 1 5 4 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158553153687585 0 1 9 8 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
            · exact Or.inr (fast10 186333985269025 0 1 6 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e3 G with r0_5|b0_5
        · rcases e43 G with r5_7|b5_7
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 129965854052385 0 1 9 8 3 10 11 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_0 G r0_5))
            · rcases e13 G with r1_5|b1_5
              · rcases e45 G with r5_9|b5_9
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 579897353505 0 1 4 6 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 123368784287265 0 1 9 8 3 2 11 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_0 G r0_5))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 225358467105 0 1 9 8 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · exact Or.inr (fast10 57611231852545 0 4 11 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 92950079353345 0 2 3 10 11 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
              · exact Or.inr (fast10 94599342487585 0 1 5 4 11 10 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_0 G b0_7))
          · exact Or.inr (fast10 130041419149825 0 2 3 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
        · exact Or.inr (fast10 76457399514625 0 5 4 11 10 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
  · rcases e37 G with r4_7|b4_7
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 158469132272400 1 9 2 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_1 G r1_11))
      · rcases e3 G with r0_5|b0_5
        · rcases e41 G with r4_11|b4_11
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 70370448344865 0 1 4 11 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 92567158259745 0 1 9 10 11 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 88186291617825 0 1 9 8 11 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                · rcases e18 G with r1_10|b1_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 73667389523745 0 1 10 11 4 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 73668983488545 0 1 10 11 6 7 4 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) r3_5 (r5_0 G r0_5))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e45 G with r5_9|b5_9
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 150849573945360 1 8 9 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (fast10 76294339459105 0 1 8 11 10 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 130122917290240 2 3 4 5 9 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                        · exact Or.inr (fast10 8287679698465 0 1 5 4 3 2 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 52778010707745 0 1 11 4 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · exact Or.inr (fast10 74103906138145 0 1 10 11 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e50 G with r6_10|b6_10
            · rcases e13 G with r1_5|b1_5
              · rcases e43 G with r5_7|b5_7
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 88186258194465 0 1 9 8 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 52777977284385 0 1 11 6 7 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 111050751182625 0 1 4 6 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 111639154327665 0 5 4 6 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 73668983031585 0 1 10 11 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 167277823852560 1 9 8 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 151046569787505 0 5 4 7 6 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 74249941615105 0 2 10 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 169694702617345 0 7 2 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 74258374293025 0 1 10 11 4 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 130041419149825 0 2 3 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 94599342491425 0 1 5 4 11 10 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_0 G b0_7))
            · rcases e44 G with r5_8|b5_8
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 53293373325345 0 1 11 6 7 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                · exact Or.inr (fast10 132305008341505 0 2 3 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 131961416200705 0 2 3 8 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · rcases e41 G with r4_11|b4_11
          · rcases e50 G with r6_10|b6_10
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 167127500010000 1 2 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e35 G with r3_11|b3_11
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 95210955751440 1 4 5 3 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 70576605990945 0 1 9 11 6 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 113613028327440 1 4 5 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 92978047115280 1 7 6 10 11 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_1 G r1_9))
                            · exact Or.inr (fast10 380800221985 0 1 2 3 9 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e46 G with r5_10|b5_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 148434227254305 0 1 4 2 3 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 167276098905360 1 9 8 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 363363264385 0 5 4 8 9 3 2 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_1 G b1_2) b1_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 10330279278625 0 1 7 6 8 9 3 2 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_0 G b0_5))
                          · exact Or.inr (fast10 434675218465 0 1 7 6 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 113630490149665 0 1 2 3 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · rcases e48 G with r6_8|b6_8
                  · rcases e40 G with r4_10|b4_10
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 225041682465 0 1 9 8 6 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 167276165156880 1 9 8 6 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 130041560204065 0 1 2 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 132302183686945 0 1 2 8 9 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 92877208183585 0 1 2 10 11 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · rcases e38 G with r4_8|b4_8
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 654534193680 1 2 3 5 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167277541720080 1 9 8 4 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 10266995606305 0 1 2 3 9 8 7 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_0 G b0_5))
              · exact Or.inr (fast10 9159707944705 0 5 4 8 9 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 76457399514625 0 5 4 11 10 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
    · rcases e47 G with r5_11|b5_11
      · rcases e9 G with r0_11|b0_11
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 158535973819425 0 1 9 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
          · rcases e46 G with r5_10|b5_10
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 158331692078625 0 1 4 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 167349197340705 0 1 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e13 G with r1_5|b1_5
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 167333091213345 0 1 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 158331126104865 0 1 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 167127752393505 0 1 2 3 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 123733818753825 0 1 2 3 5 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 167125873804065 0 1 2 3 5 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 129742512145185 0 1 2 3 5 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 150931426128385 0 2 3 9 8 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 167424811282945 0 2 3 9 8 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 131960280789505 0 2 3 8 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 129742512145185 0 1 2 3 5 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 158331408237345 0 1 2 3 5 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 167424100545025 0 2 3 9 8 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 111567154328065 0 2 3 7 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 113612632502785 0 2 3 8 9 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 3743467328545 0 1 10 2 3 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                              · exact Or.inr (fast10 151141023242785 0 1 6 7 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 158555283259425 0 1 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150856554381345 0 1 9 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169696422806305 0 1 2 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e8 G with r0_10|b0_10
                            · rcases e55 G with r7_11|b7_11
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 150635077251105 0 1 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 298657987105 0 1 3 9 8 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 150839325192225 0 1 9 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 94590758109985 0 1 2 3 11 10 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_0 G b0_7))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 150633214858785 0 1 4 5 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e31 G with r3_7|b3_7
                                          · exact Or.inl (fast9 150634825469985 0 1 4 5 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 150633216955425 0 1 4 2 3 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (fast10 113491635216640 2 3 9 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
                                      · exact Or.inr (fast10 167149933380385 0 1 2 3 8 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 93013539857185 0 1 2 10 11 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 436067713825 0 1 2 3 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e57 G with r8_11|b8_11
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 128197881626640 1 4 5 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 11018896360225 0 1 2 3 8 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 169704475869985 0 1 2 3 9 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169348419765025 0 1 2 3 8 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 148806121898785 0 1 2 3 9 8 10 11 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 581266872865 0 1 5 4 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e10 G with r1_2|b1_2
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 123798242538000 1 2 3 5 4 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                · exact Or.inr (fast10 113548743750145 0 2 3 9 8 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 8068641932065 0 1 2 3 9 8 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
        · rcases e44 G with r5_8|b5_8
          · rcases e49 G with r6_9|b6_9
            · rcases e46 G with r5_10|b5_10
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 653966599440 1 4 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e3 G with r0_5|b0_5
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 57691452997665 0 1 11 10 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 92874483105825 0 1 4 10 11 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 516848370465 0 1 2 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 111639206572560 1 2 3 5 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_1 G r1_8))
                              · exact Or.inr (fast10 186107107497505 0 1 8 9 3 2 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_4 G b4_7) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185853170447905 0 1 5 4 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186188711871265 0 1 2 3 9 8 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333937231105 0 5 4 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186115437310465 0 2 3 9 8 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e10 G with r1_2|b1_2
              · rcases e40 G with r4_10|b4_10
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 129744926749200 1 2 3 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                  · exact Or.inr (fast10 186196294657825 0 1 7 6 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186180222595585 0 2 3 8 9 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186197401944865 0 1 2 3 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186251798083585 0 7 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 130041418166785 0 2 3 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))

theorem b910_529 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (b3_9 : G.blue 3 9) (r1_11 : G.red 1 11) (r6_11 : G.red 6 11) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (b5_6 : G.blue 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e47 G with r5_11|b5_11
    · rcases e32 G with r3_8|b3_8
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 158765482655760 1 4 5 3 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_1 G r1_11))
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 71023277010960 1 4 5 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158553153687585 0 1 9 8 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 132164740534305 0 1 9 8 3 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
              · exact Or.inr (fast10 185853237421825 0 4 5 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e10 G with r1_2|b1_2
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 654819275280 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 167127751668240 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e2 G with r0_4|b0_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 123798242538000 1 2 3 5 4 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                · rcases e39 G with r4_9|b4_9
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 123146754147105 0 1 2 3 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 52778576205345 0 1 11 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150633216099105 0 1 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 95210839683600 1 2 3 5 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 169360314806785 0 2 3 7 6 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 167376860750080 2 3 9 4 5 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
              · exact Or.inr (fast10 6895445881345 0 2 3 9 8 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
        · rcases e38 G with r4_8|b4_8
          · rcases e46 G with r5_10|b5_10
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 167413537727760 1 4 8 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e55 G with r7_11|b7_11
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 113251115569185 0 1 4 6 7 11 10 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_0 G r0_3))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 148657565663265 0 1 9 8 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 93013794750480 1 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 167276098905360 1 9 8 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 654820287265 0 1 2 4 5 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                      · exact Or.inr (fast10 129764024664865 0 1 2 3 8 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 132164844060705 0 1 9 8 4 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                  · exact Or.inr (fast10 129766155895585 0 1 2 3 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
            · exact Or.inr (fast10 8068792337185 0 1 2 3 9 8 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 372211401505 0 1 2 3 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 130041568571905 0 2 3 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 6896266719745 0 2 3 9 8 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_530 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (b3_9 : G.blue 3 9) (r1_11 : G.red 1 11) (r6_11 : G.red 6 11) (b2_8 : G.blue 2 8) (b1_4 : G.blue 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e52 G with r7_8|b7_8
    · exact Or.inl (fast9 167277256638480 1 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
    · rcases e22 G with r2_6|b2_6
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 167276165752080 1 9 8 6 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e45 G with r5_9|b5_9
          · rcases e43 G with r5_7|b5_7
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 111256954509345 0 1 9 5 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
              · rcases e41 G with r4_11|b4_11
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 130030291656960 2 3 8 9 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150839373092385 0 1 9 5 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 158480138004240 1 9 8 4 5 3 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_1 G r1_11))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 70988671169040 1 2 3 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 167265189250320 1 9 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 158538101970465 0 1 9 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 186189097222945 0 1 2 3 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 150657259946785 0 1 2 3 8 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167265189250320 1 9 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 148452944353825 0 1 4 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150839373092385 0 1 9 5 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 167276095952400 1 9 8 5 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 167263293699600 1 9 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 167149931034145 0 1 4 5 8 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 169352825623585 0 1 4 2 3 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 92395064764705 0 1 4 10 11 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 167265189250320 1 9 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 75902390348065 0 1 4 11 10 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 581267855905 0 1 4 5 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 380796888865 0 1 4 5 9 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · rcases e47 G with r5_11|b5_11
        · rcases e44 G with r5_8|b5_8
          · rcases e40 G with r4_10|b4_10
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 167277538770960 1 9 8 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 165152100974625 0 1 9 8 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 7178236959265 0 1 4 5 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 185853272065825 0 1 4 5 7 6 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 4834673784865 0 1 4 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 436631468065 0 1 4 5 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 94590904502305 0 1 4 5 11 10 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e23 G with r2_7|b2_7
    · rcases e57 G with r8_11|b8_11
      · rcases e35 G with r3_11|b3_11
        · rcases e30 G with r3_6|b3_6
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 88184378191905 0 1 9 8 11 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e55 G with r7_11|b7_11
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 88184395948065 0 1 9 8 11 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 141182373208320 2 3 5 4 6 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_2 G r2_7))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 158482015737360 1 9 8 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                      · exact Or.inr (fast10 574070421025 0 1 4 5 8 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 6049046436385 0 1 4 5 10 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 106135440072960 2 3 5 4 6 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                · exact Or.inr (fast10 111602313697825 0 1 4 5 10 11 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 5526167717665 0 1 4 5 10 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 111639089347105 0 1 4 5 10 11 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
      · exact Or.inr (fast10 111630499420705 0 1 4 5 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 6007053060385 0 1 4 5 10 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))

theorem b910_531 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (b3_9 : G.blue 3 9) (r1_11 : G.red 1 11) (b6_11 : G.blue 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e10 G with r1_2|b1_2
  · rcases e15 G with r1_7|b1_7
    · rcases e40 G with r4_10|b4_10
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 653427762960 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 167127214928400 1 2 3 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e39 G with r4_9|b4_9
            · rcases e3 G with r0_5|b0_5
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 443263844385 0 1 7 6 4 9 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_0 G r0_5))
                · rcases e20 G with r2_4|b2_4
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 53137345251105 0 1 11 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 436346499600 1 2 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 5498440419105 0 1 7 6 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 57518211893025 0 1 11 10 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e13 G with r1_5|b1_5
                              · rcases e2 G with r0_4|b0_4
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 6597951981345 0 1 7 6 4 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 413199075105 0 1 7 6 4 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 105553998481185 0 1 7 6 4 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 88248702895905 0 1 8 9 11 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                · rcases e28 G with r3_4|b3_4
                                                  · rcases e22 G with r2_6|b2_6
                                                    · exact Or.inl (fast9 287873271585 0 1 8 9 4 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                    · rcases e23 G with r2_7|b2_7
                                                      · exact Or.inl (fast9 14589134625 0 1 8 4 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                      · rcases e11 G with r1_3|b1_3
                                                        · rcases e54 G with r7_10|b7_10
                                                          · exact Or.inl (fast9 92359791904545 0 1 7 10 11 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                          · rcases e55 G with r7_11|b7_11
                                                            · exact Or.inl (fast9 75867117487905 0 1 7 11 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                            · rcases e14 G with r1_6|b1_6
                                                              · rcases e37 G with r4_7|b4_7
                                                                · rcases e52 G with r7_8|b7_8
                                                                  · exact Or.inl (fast9 22608774945 0 1 6 7 8 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                  · rcases e53 G with r7_9|b7_9
                                                                    · exact Or.inl (fast9 344731322145 0 1 6 7 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                    · rcases e48 G with r6_8|b6_8
                                                                      · exact Or.inl (fast9 360837449505 0 1 6 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                      · rcases e49 G with r6_9|b6_9
                                                                        · exact Or.inl (fast9 296412940065 0 1 6 9 8 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                        · rcases e46 G with r5_10|b5_10
                                                                          · exact Or.inl (fast9 111053229208080 1 2 3 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                                                                          · exact Or.inr (fast10 148733264146945 0 2 3 9 8 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 167827579674880 2 3 8 5 4 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                                                              · exact Or.inr (fast10 167635308270625 0 1 6 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 148870696809505 0 1 3 2 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 9305740030465 0 2 3 4 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 148862106883105 0 1 8 2 3 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 144481240241185 0 1 10 2 3 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 131961416200705 0 2 3 8 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 92610073534720 2 3 9 10 11 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_2 G b2_8))
                                · exact Or.inr (fast10 6960122049025 0 2 3 8 9 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 7178051164705 0 1 5 7 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 7732388403745 0 1 4 5 7 6 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111276287729920 2 3 9 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
              · exact Or.inr (fast10 130041285456385 0 2 3 9 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
            · exact Or.inr (fast10 150883934675200 2 3 9 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
      · rcases e38 G with r4_8|b4_8
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 371921990160 1 2 3 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_1 G r1_7))
          · exact Or.inr (fast10 148711788655105 0 2 3 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 148733258248705 0 2 3 9 8 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 95138693028385 0 1 7 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 148806272303905 0 1 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_532 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b0_7 : G.blue 0 7) (b3_9 : G.blue 3 9) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e38 G with r4_8|b4_8
    · rcases e14 G with r1_6|b1_6
      · rcases e43 G with r5_7|b5_7
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 225326764065 0 1 9 8 4 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_0 G r0_3))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 653678564880 1 6 7 5 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e47 G with r5_11|b5_11
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 223448762145 0 1 9 8 4 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                · exact Or.inr (fast10 57608407447585 0 1 11 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · rcases e52 G with r7_8|b7_8
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 654753284880 1 6 2 3 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 57611081316385 0 1 11 10 8 9 3 2 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 53367657559585 0 1 11 5 4 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
        · rcases e41 G with r4_11|b4_11
          · rcases e50 G with r6_10|b6_10
            · rcases e28 G with r3_4|b3_4
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 223448762145 0 1 9 8 4 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 653680661520 1 6 7 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 57610822776865 0 1 11 10 8 9 3 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_0 G b0_5))
              · exact Or.inr (fast10 57611090685985 0 1 11 10 8 9 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))
            · rcases e2 G with r0_4|b0_4
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 223478376225 0 1 9 8 5 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e27 G with r2_11|b2_11
                  · rcases e40 G with r4_10|b4_10
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 132164734244385 0 1 9 8 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                      · exact Or.inr (fast10 57210666261025 0 1 11 10 6 7 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57754431887905 0 1 11 10 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 62017868157985 0 1 11 2 3 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 6895697539585 0 2 3 9 8 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 130041419149825 0 2 3 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
      · exact Or.inr (fast10 130041560183425 0 2 3 9 8 10 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11) b1_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e46 G with r5_10|b5_10
      · rcases e14 G with r1_6|b1_6
        · rcases e37 G with r4_7|b4_7
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 130395245921040 1 6 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
            · rcases e45 G with r5_9|b5_9
              · rcases e9 G with r0_11|b0_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 167559616791585 0 1 6 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 167332000326945 0 1 9 6 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 57748670674465 0 1 11 10 8 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · rcases e51 G with r6_11|b6_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150839373092385 0 1 9 5 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 653679421200 1 6 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 207891044385 0 1 9 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 208428160545 0 1 9 5 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 57828815435280 1 6 11 10 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 148435835892240 1 2 3 5 4 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_1 G r1_6))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 132240267813120 2 3 5 9 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                                    · exact Or.inr (fast10 169686155159425 0 7 6 8 9 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e13 G with r1_5|b1_5
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 654028530960 1 5 4 7 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 57214702876705 0 1 11 10 7 6 3 2 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 169621151167105 0 2 3 9 8 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 57755868109345 0 1 11 10 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 57214710057505 0 1 11 10 7 6 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_0 G b0_2))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e4 G with r0_6|b0_6
                              · rcases e40 G with r4_10|b4_10
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 94766461550625 0 1 9 5 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 53286053185825 0 1 11 5 4 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 57684095502625 0 1 11 10 4 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
                              · exact Or.inr (fast10 57610980063265 0 1 11 10 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 52796009589025 0 1 11 8 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e40 G with r4_10|b4_10
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 149053675733520 1 2 6 7 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 9897056355105 0 1 2 3 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 57176909771280 1 2 11 10 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_1 G r1_6))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 8797545775905 0 1 2 3 7 6 4 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                · exact Or.inr (fast10 141101103277825 0 5 4 8 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3299987457825 0 1 10 4 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · exact Or.inr (fast10 109214693366305 0 1 10 8 9 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 53293374595105 0 1 11 6 7 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 148733258248705 0 2 3 9 8 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 148806272303905 0 1 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 57745843067425 0 1 11 10 8 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e45 G with r5_9|b5_9
              · rcases e47 G with r5_11|b5_11
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 93012656943120 1 6 7 10 11 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167125823285025 0 1 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 130395245921040 1 6 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 129742431405345 0 1 6 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 6599004690465 0 1 6 4 5 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 654752044560 1 6 4 5 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 95210872964880 1 6 4 5 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_1 G r1_9))
                                      · rcases e40 G with r4_10|b4_10
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 7216963199760 1 3 2 6 7 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_1 G r1_9))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 9415413945360 1 6 7 2 3 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_1 G r1_9))
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 7905042519585 0 1 9 5 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 57555145484065 0 1 11 10 9 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 57756036209185 0 1 11 10 4 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 53357788437025 0 1 11 6 7 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57610812946465 0 1 11 10 8 9 3 2 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_0 G b0_4))
                        · exact Or.inr (fast10 57198093179425 0 1 11 10 8 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57692685690145 0 1 11 10 2 3 9 8 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 130041418166785 0 2 3 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 57745843067425 0 1 11 10 8 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57755767839265 0 1 11 10 7 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 130041560183425 0 2 3 9 8 10 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11) b1_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 57754430904865 0 1 11 10 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 57611231721505 0 1 11 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_533 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (r5_8 : G.red 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · exact Or.inl (fast9 167278075510800 1 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e14 G with r1_6|b1_6
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 53430558523425 0 1 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e41 G with r4_11|b4_11
        · rcases e22 G with r2_6|b2_6
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 158699083023120 1 6 2 3 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_1 G r1_11))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 223461414945 0 1 9 8 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
              · rcases e12 G with r1_4|b1_4
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 158349122491920 1 4 5 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 167147280234000 1 6 4 5 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 167486547981840 1 4 5 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 167276179387920 1 9 8 5 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 10046033725200 1 9 8 5 4 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_1 G r1_10))
                            · exact Or.inr (fast10 4025548306465 0 1 10 7 6 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 130105451085840 1 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150858315989025 0 1 9 8 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 93011853050640 1 6 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 88613806555920 1 6 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 123370944725025 0 1 9 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 88614897058320 1 2 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 74321564401680 1 4 10 11 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_1 G r1_9))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e59 G with r9_11|b9_11
                                            · rcases e52 G with r7_8|b7_8
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 654787814160 1 3 2 6 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 106069931261985 0 1 4 6 7 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                                  · rcases e27 G with r2_11|b2_11
                                                    · exact Or.inl (fast9 158481731815440 1 9 8 4 5 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_1 G r1_11))
                                                    · exact Or.inr (fast10 76592159556385 0 1 2 11 10 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 8424584004385 0 1 2 3 5 4 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 132377770738465 0 1 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 8828747137825 0 1 2 3 5 4 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 6621137158945 0 1 2 3 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 123370944725025 0 1 9 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158555283259425 0 1 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 186398130069505 0 6 7 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 9523675083265 0 2 3 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 158482267702800 1 9 8 5 4 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                        · exact Or.inr (fast10 9523927720705 0 3 2 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e27 G with r2_11|b2_11
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 88613806552080 1 6 3 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 9523926618145 0 1 4 5 3 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e2 G with r0_4|b0_4
            · rcases e13 G with r1_5|b1_5
              · rcases e58 G with r9_10|b9_10
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 148868986109985 0 1 6 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 130105451085840 1 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                    · exact Or.inr (fast10 728118810145 0 1 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 105778473664545 0 1 9 8 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e37 G with r4_7|b4_7
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150651970977825 0 1 5 8 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 94559124686625 0 1 6 7 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_0 G r0_4))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 18878138145 0 1 5 8 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 52803486189345 0 1 11 7 6 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 123370944725025 0 1 9 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 132668089979905 0 6 7 2 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73698795651105 0 1 10 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 141246797709345 0 1 5 4 6 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 109212436306465 0 1 10 8 9 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 73670120077345 0 1 10 11 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 169463110919425 0 9 7 6 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 132668375499265 0 2 6 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 95285866934785 0 2 3 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 9523925370145 0 1 5 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 9523925501185 0 4 5 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e10 G with r1_2|b1_2
          · rcases e49 G with r6_9|b6_9
            · rcases e52 G with r7_8|b7_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 76519983939600 1 6 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 646263878160 1 2 3 4 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_1 G r1_9))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 111705426427920 1 6 4 5 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 92940558938640 1 2 3 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 74184127414800 1 2 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 70885592543760 1 2 3 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 130105450954785 0 1 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 27270857505 0 1 2 3 7 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 434986063905 0 1 5 7 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 369526063905 0 1 2 3 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 150635045782305 0 1 2 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e48 G with r6_8|b6_8
                                              · rcases e42 G with r5_6|b5_6
                                                · rcases e50 G with r6_10|b6_10
                                                  · exact Or.inl (fast9 132166500483105 0 1 9 8 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 53357609091105 0 1 11 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 7324084744705 0 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 9523927724545 0 2 3 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 7324938023425 0 2 3 4 5 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 132668324196865 0 2 3 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 31762716705 0 1 5 4 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 581051953680 1 2 3 7 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                        · exact Or.inr (fast10 132668089319425 0 6 7 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 5124741494785 0 6 7 10 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 9522786887425 0 6 7 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 53430558523920 1 2 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 132667248236065 0 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e13 G with r1_5|b1_5
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 141246766252065 0 1 6 4 5 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                            · exact Or.inr (fast10 97201991983360 2 3 5 4 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                          · exact Or.inr (fast10 9523925370145 0 1 5 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 9522537452545 0 7 6 2 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 113977699152385 0 2 3 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 113939195441665 0 2 3 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 132667250459425 0 1 2 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · rcases e45 G with r5_9|b5_9
      · rcases e38 G with r4_8|b4_8
        · rcases e41 G with r4_11|b4_11
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150841235669025 0 1 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e1 G with r0_3|b0_3
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 208142702625 0 1 9 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 53218945308705 0 1 11 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 113455860652065 0 1 9 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 207891044385 0 1 9 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 140945631055905 0 1 9 5 4 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 53430558523425 0 1 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 169695281973025 0 1 6 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11034901706785 0 1 6 7 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 5524462143265 0 1 6 7 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e25 G with r2_9|b2_9
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 74287206048000 2 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 158606822875920 1 3 2 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 123370944725025 0 1 9 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e47 G with r5_11|b5_11
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 105779010404385 0 1 9 8 5 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 88614897066240 2 3 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 158468565058320 1 9 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 88168826668065 0 1 9 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 158555283267840 2 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 105778473664545 0 1 9 8 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 6005498478625 0 1 6 7 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 53430558523425 0 1 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 132667832030785 0 7 6 1 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 53220106371105 0 1 11 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 130038783580705 0 1 6 9 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148435774353985 0 2 3 1 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 9241062879265 0 1 3 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · rcases e43 G with r5_7|b5_7
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 53357546176545 0 1 11 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · exact Or.inr (fast10 6005498877985 0 1 6 7 10 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                  · exact Or.inr (fast10 11584656140065 0 1 6 7 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 111051807365665 0 1 6 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 5524460902945 0 1 6 7 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 6005496781345 0 1 6 7 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_534 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (r0_5 : G.red 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · exact Or.inl (fast9 53220107354145 0 1 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
  · rcases e58 G with r9_10|b9_10
    · exact Or.inl (fast9 92566873178145 0 1 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
    · rcases e50 G with r6_10|b6_10
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 53211550973985 0 1 11 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · rcases e35 G with r3_11|b3_11
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 105760693450785 0 1 9 6 7 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
            · rcases e41 G with r4_11|b4_11
              · rcases e14 G with r1_6|b1_6
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 123368650597665 0 1 9 8 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 106142938366065 0 5 4 6 7 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 123441715372065 0 1 6 9 8 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 123420240536865 0 1 6 9 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 87962064283425 0 1 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 123146436371745 0 1 6 7 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 128642971087905 0 1 3 2 10 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 70802663288865 0 1 3 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 123421884690465 0 1 3 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 75868040343585 0 1 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 132313349505280 2 4 5 3 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                                  · exact Or.inr (fast10 151343494078720 2 3 5 4 8 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 111258788954145 0 1 9 6 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 123146184713505 0 1 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 663157553185 0 1 3 5 4 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 150677771072545 0 1 3 2 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 113457275338785 0 1 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 6958661212705 0 1 7 8 9 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 129949949755425 0 1 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 5524460902945 0 1 6 7 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · rcases e5 G with r0_7|b0_7
                · rcases e22 G with r2_6|b2_6
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 70369676908065 0 1 7 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 130103964600865 0 1 7 8 9 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 95075983171840 2 3 5 4 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                · exact Or.inr (fast10 113840797069825 0 2 3 5 4 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 111258788954145 0 1 9 6 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
            · rcases e14 G with r1_6|b1_6
              · rcases e22 G with r2_6|b2_6
                · rcases e5 G with r0_7|b0_7
                  · rcases e12 G with r1_4|b1_4
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 148436553000225 0 1 4 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 88186006536225 0 1 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 148436586546465 0 1 4 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 88551071088705 0 5 4 1 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 148436590724385 0 1 4 5 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 158331941639745 0 5 4 1 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186398900826625 0 2 3 5 4 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 76308693924385 0 1 3 11 10 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (fast10 3596507126305 0 1 10 9 8 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 148867865877025 0 1 4 5 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 76311377293825 0 2 3 11 10 9 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 57546563395840 2 3 11 10 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 148460963994145 0 1 6 7 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e15 G with r1_7|b1_7
        · rcases e5 G with r0_7|b0_7
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 70803468582945 0 1 7 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e31 G with r3_7|b3_7
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 371852543745 0 5 4 6 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                · rcases e12 G with r1_4|b1_4
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 94560418236225 0 5 4 1 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 434724421665 0 1 7 3 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 413249586465 0 1 7 3 2 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 74081065500705 0 1 10 11 7 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 113960920817920 2 3 5 4 8 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 53211550973985 0 1 11 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 3325722860065 0 1 10 6 7 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 52778296165665 0 1 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 8132927621665 0 1 4 5 8 9 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                    · exact Or.inr (fast10 113838112594465 0 1 4 5 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
              · rcases e12 G with r1_4|b1_4
                · rcases e16 G with r1_8|b1_8
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 132230862077985 0 1 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 106207362875505 0 5 4 6 7 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 7324084744705 0 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 113457275338785 0 1 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 6612224154145 0 1 8 5 4 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 6620813957665 0 1 4 5 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 9305739047425 0 2 3 5 4 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 5524209244705 0 1 7 6 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_535 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · exact Or.inl (fast9 167422715101200 1 7 6 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (fast9 57763138240545 0 1 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
    · rcases e53 G with r7_9|b7_9
      · rcases e21 G with r2_5|b2_5
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 653427766800 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 275774871585 0 1 7 9 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 167401239893520 1 7 6 9 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 167422714709520 1 7 6 9 8 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_5 r5_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e59 G with r9_11|b9_11
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 158881414456080 1 3 2 5 4 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_1 G r1_11))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 149053086328080 1 7 4 5 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 130293089697825 0 1 7 4 5 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167414158721040 1 7 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150633972041505 0 1 7 6 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 158881413223440 1 4 5 2 3 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_1 G r1_11))
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167401542254625 0 1 7 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 111671417898000 1 4 5 2 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                                            · exact Or.inr (fast10 185836090128385 0 5 4 8 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 141356556383760 1 7 6 4 5 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 113286645501985 0 1 4 5 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 169352578281505 0 1 3 5 4 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 113286645624865 0 1 3 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167414158721040 1 7 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 111671166370320 1 2 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                                  · exact Or.inr (fast10 94594943890465 0 1 3 2 11 10 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 76381709493025 0 1 2 11 10 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167401542254625 0 1 7 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 149053138552080 1 7 6 3 2 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                          · exact Or.inr (fast10 185853241864225 0 1 3 6 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e18 G with r1_10|b1_10
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 5018792374800 1 2 3 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 148642717827105 0 1 9 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 148436559409680 1 2 3 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                            · exact Or.inr (fast10 113613312589825 0 5 4 8 9 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 74045247285025 0 1 10 11 9 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 113627665875745 0 1 2 3 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 148642717827105 0 1 9 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
          · rcases e35 G with r3_11|b3_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 75868859216400 1 2 3 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
              · rcases e51 G with r6_11|b6_11
                · rcases e50 G with r6_10|b6_10
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 93012398991120 1 7 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 113525473738785 0 1 7 9 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 130361440108560 1 7 6 4 5 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_1 G r1_9))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167401542254625 0 1 7 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 167349734211600 1 7 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 57726899462400 2 3 11 10 5 4 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_7 G r7_9) (r7_2 G r2_7))
                              · exact Or.inr (fast10 507973894945 0 1 2 7 6 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 8828998796065 0 1 2 3 5 4 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 148462680163105 0 1 2 3 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · rcases e22 G with r2_6|b2_6
              · rcases e58 G with r9_10|b9_10
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 76279541962785 0 1 7 11 10 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 9415163270160 1 7 6 2 3 4 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_1 G r1_9))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 167349734211600 1 7 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 167264086525200 1 9 7 6 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 113286895064065 0 5 4 2 3 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 167349734211600 1 7 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 95076233528065 0 5 2 3 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 111070691948545 0 5 4 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e22 G with r2_6|b2_6
        · rcases e35 G with r3_11|b3_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 148434948821025 0 1 7 6 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
            · rcases e14 G with r1_6|b1_6
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 167276182897680 1 9 8 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e18 G with r1_10|b1_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 111703547408400 1 6 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 115449316987920 1 7 6 2 3 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_1 G r1_10))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 148642717827105 0 1 9 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · exact Or.inr (fast10 113905221579265 0 2 3 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 94560457343760 1 6 2 3 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_1 G r1_7))
                    · exact Or.inr (fast10 3660931635745 0 1 10 8 9 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 370500147745 0 1 6 7 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e14 G with r1_6|b1_6
            · rcases e37 G with r4_7|b4_7
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 148436525859600 1 6 2 3 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                · rcases e4 G with r0_6|b0_6
                  · rcases e18 G with r1_10|b1_10
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 94781497147425 0 1 9 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 3300267497505 0 1 10 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 6598031603745 0 1 7 4 5 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 3880121597985 0 1 10 5 4 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 57828060460560 1 7 11 10 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 8797593944865 0 1 2 3 7 4 5 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 148436559409680 1 2 3 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167127184442145 0 1 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 186334557978625 0 5 4 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 76417021181985 0 1 7 11 10 5 4 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 111630506083105 0 1 2 3 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 4915148173825 0 2 3 10 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 92949377462785 0 2 3 10 11 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 167264623395600 1 9 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                      · exact Or.inr (fast10 74182686234145 0 1 10 11 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 95140406575105 0 5 4 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 76375267029505 0 2 3 11 10 8 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 370500147745 0 1 6 7 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · rcases e11 G with r1_3|b1_3
          · rcases e35 G with r3_11|b3_11
            · rcases e9 G with r0_11|b0_11
              · rcases e12 G with r1_4|b1_4
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 158765731034145 0 1 3 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 162729991480080 1 3 2 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 80265800527905 0 1 3 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 167126647590945 0 1 7 6 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 11585508820225 0 5 4 3 2 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11357623912705 0 5 4 8 9 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 663694300705 0 1 4 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 186334557778945 0 5 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e8 G with r0_10|b0_10
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 115656297480225 0 1 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 148804572086785 0 2 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 169613998458625 0 5 8 9 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 517101663265 0 1 3 2 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))

theorem b910_536 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (r2_5 : G.red 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (fast9 167126360159760 1 7 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e53 G with r7_9|b7_9
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 275774871585 0 1 7 9 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 653427766800 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
        · rcases e59 G with r9_11|b9_11
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 149053137749520 1 7 6 4 5 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 158881414456080 1 3 2 5 4 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_1 G r1_11))
              · rcases e41 G with r4_11|b4_11
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 158880022951440 1 7 6 4 5 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_1 G r1_11))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 158910087693840 1 7 6 4 5 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e12 G with r1_4|b1_4
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 158881413223440 1 4 5 2 3 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_1 G r1_11))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 106036707132705 0 1 4 5 2 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 88470289777680 1 4 5 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 105897595045665 0 1 7 6 9 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 94578018518785 0 4 5 8 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158536998193185 0 1 9 7 6 4 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 186259851139105 0 1 4 5 3 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e52 G with r7_8|b7_8
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 113611431739425 0 1 7 8 9 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 167264337200400 1 9 6 7 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 130041308526625 0 1 3 9 8 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 94833843044385 0 1 7 9 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 94590373737505 0 1 3 2 11 10 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                            · exact Or.inr (fast10 94594950771745 0 1 3 2 11 10 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 132237759165985 0 1 3 9 8 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 158880022951440 1 7 6 4 5 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_1 G r1_11))
                  · exact Or.inr (fast10 150929452513825 0 1 3 9 8 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
          · rcases e12 G with r1_4|b1_4
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 111671166239760 1 4 5 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
              · rcases e4 G with r0_6|b0_6
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 551790273825 0 1 4 5 2 3 7 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 509109011745 0 1 4 5 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 483339232545 0 1 4 5 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 551791506465 0 1 3 2 5 4 7 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_7 r7_9 (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 129967942336545 0 1 9 8 6 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 132375197135905 0 1 3 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 151141067272705 0 2 3 7 6 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 148436589630480 1 4 5 2 3 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                            · exact Or.inr (fast10 169905741963520 2 3 6 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                          · exact Or.inr (fast10 151141023242785 0 1 6 7 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 130331950723585 0 2 3 7 6 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                · rcases e31 G with r3_7|b3_7
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 590141871120 1 4 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 167264018449680 1 9 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 94845771684385 0 1 8 9 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 6612546241825 0 1 8 3 2 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 94848348620545 0 5 8 9 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 132375191460385 0 1 4 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e41 G with r4_11|b4_11
      · rcases e14 G with r1_6|b1_6
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 158553054139920 1 6 9 8 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_1 G r1_11))
          · rcases e4 G with r0_6|b0_6
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 53356535219745 0 1 11 4 5 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 53326470477345 0 1 11 4 5 2 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_0 G r0_6))
                · rcases e50 G with r6_10|b6_10
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 87962062067745 0 1 6 7 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 70369707132705 0 1 7 11 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 111051555800865 0 1 7 6 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 167569558354465 0 1 3 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                            · exact Or.inr (fast10 9239894044705 0 1 3 6 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 150995608809505 0 1 3 8 9 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 10331420111905 0 1 3 2 8 9 7 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_0 G b0_5))
            · rcases e40 G with r4_10|b4_10
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 111671166370320 1 2 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                · exact Or.inr (fast10 7179479302945 0 1 2 3 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 7179478577665 0 2 3 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 9166591662625 0 1 6 7 9 8 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · rcases e14 G with r1_6|b1_6
        · rcases e31 G with r3_7|b3_7
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 52777790756385 0 1 11 7 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 653680657680 1 6 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
              · exact Or.inr (fast10 4980456436225 0 2 3 10 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 148804521767425 0 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 9166591662625 0 1 6 7 9 8 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_537 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (_b2_5 : G.blue 2 5) (r4_9 : G.red 4 9) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · exact Or.inl (fast9 167422707398160 1 7 6 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e20 G with r2_4|b2_4
    · exact Or.inl (fast9 167401232889360 1 7 6 9 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 167495722102800 1 7 6 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 167469952300560 1 7 6 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e11 G with r1_3|b1_3
          · rcases e5 G with r0_7|b0_7
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 92361533632545 0 1 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 92773844201505 0 1 3 10 11 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 74257132888080 1 3 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 57658191532065 0 1 11 10 3 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 94845770701345 0 1 8 9 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e51 G with r6_11|b6_11
              · rcases e48 G with r6_8|b6_8
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 74248543084560 1 3 10 11 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_1 G r1_4))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 57828094006800 1 7 11 10 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 509645903905 0 1 4 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 74150871179280 1 3 10 11 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 92979180614160 1 2 3 10 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_1 G r1_9))
                    · exact Or.inr (fast10 113286898008865 0 1 2 3 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 148806274397185 0 5 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · rcases e9 G with r0_11|b0_11
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 167333620641825 0 1 9 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e51 G with r6_11|b6_11
                · rcases e48 G with r6_8|b6_8
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 167332010030625 0 1 9 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 92939703877665 0 1 7 10 11 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 76309624061985 0 1 7 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 8286696911905 0 1 3 2 6 7 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                      · exact Or.inr (fast10 516563809825 0 1 3 7 6 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 507974858785 0 1 3 7 6 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 113250864282145 0 1 3 7 6 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 186332865705505 0 1 3 5 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_538 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (_b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (b2_5 : G.blue 2 5) (r4_9 : G.red 4 9) (_b3_10 : G.blue 3 10) (r7_8 : G.red 7 8) (r2_10 : G.red 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 167401232885520 1 7 6 9 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 113457265416225 0 1 9 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
    · rcases e14 G with r1_6|b1_6
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 167422153942800 1 6 4 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 111705422050320 1 6 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
          · rcases e12 G with r1_4|b1_4
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 95177599518480 1 4 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_1 G r1_9))
              · rcases e41 G with r4_11|b4_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 167333335295760 1 4 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 92842563609360 1 3 2 10 11 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151004406546465 0 1 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 74322094129680 1 2 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 167423848415265 0 1 4 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 158627695951905 0 1 6 9 8 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 11366789301025 0 1 2 3 9 8 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 186332865717025 0 1 2 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e13 G with r1_5|b1_5
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 74149768200720 1 2 10 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 148803448029985 0 1 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 95137824021025 0 1 5 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e9 G with r0_11|b0_11
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 167497064251425 0 1 6 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 6620562299425 0 1 4 5 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · rcases e53 G with r7_9|b7_9
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 167487383562000 1 6 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 186332865586465 0 1 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186334555881505 0 1 4 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e53 G with r7_9|b7_9
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 167469952296720 1 7 6 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e43 G with r5_7|b5_7
            · rcases e51 G with r6_11|b6_11
              · rcases e54 G with r7_10|b7_10
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 167422707394320 1 7 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 92948293681185 0 1 7 10 11 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 167264552970000 1 9 4 5 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167333878628385 0 1 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 185852956268065 0 1 6 7 3 2 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 6078509128225 0 1 6 7 10 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 76446179564065 0 1 6 11 10 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 7178019707425 0 1 6 7 5 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 370499164705 0 1 6 7 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_539 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (b2_5 : G.blue 2 5) (r4_9 : G.red 4 9) (b3_10 : G.blue 3 10) (r7_8 : G.red 7 8) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e47 G with r5_11|b5_11
    · exact Or.inl (fast9 105777955602465 0 1 9 8 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 113474529656865 0 1 9 8 7 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
      · rcases e33 G with r3_9|b3_9
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 53221238264865 0 1 11 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 361734104865 0 1 7 8 9 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
            · rcases e11 G with r1_3|b1_3
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150909950963745 0 1 3 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 53211574597665 0 1 11 7 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 298122227745 0 1 3 9 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 130088267953185 0 1 3 2 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 384517420065 0 1 3 2 9 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 298090767120 1 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                · exact Or.inr (fast10 9458678789665 0 1 5 7 6 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 9457575089185 0 1 6 2 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74175578898465 0 1 10 11 7 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e2 G with r0_4|b0_4
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 70950008205345 0 1 3 11 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 53284522524705 0 1 11 7 6 8 9 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_0 G r0_4))
                                    · exact Or.inr (fast10 73669585295905 0 1 10 11 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                · exact Or.inr (fast10 3661587154465 0 1 10 8 9 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 3743477155105 0 1 10 3 2 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                          · exact Or.inr (fast10 11584656140065 0 1 6 7 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e13 G with r1_5|b1_5
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 70958000308305 0 6 7 11 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_1 G r1_11) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 5061738714625 0 5 4 10 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 11585509672225 0 1 5 3 2 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11365614917665 0 1 6 7 9 8 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
              · rcases e7 G with r0_9|b0_9
                · rcases e50 G with r6_10|b6_10
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 57829403000865 0 1 11 10 6 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 76485683611425 0 1 7 11 10 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 167127472878625 0 1 3 2 6 7 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 53211582431265 0 1 11 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e57 G with r8_11|b8_11
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 53139633891105 0 1 11 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 8350869763105 0 1 3 2 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                          · exact Or.inr (fast10 130395217933345 0 1 3 2 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · exact Or.inr (fast10 8828999775265 0 1 3 2 4 5 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 6087958869025 0 1 3 2 10 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                · exact Or.inr (fast10 132667251438625 0 1 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e41 G with r4_11|b4_11
          · rcases e12 G with r1_4|b1_4
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 151004406546465 0 1 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 132239509880865 0 1 4 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 53358145830945 0 1 11 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 88542515822625 0 1 5 4 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · exact Or.inr (fast10 7178051164705 0 1 5 7 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 11584656143905 0 1 6 7 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e12 G with r1_4|b1_4
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74175578898465 0 1 10 11 7 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
              · exact Or.inr (fast10 74247106304545 0 1 10 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e53 G with r7_9|b7_9
    · rcases e33 G with r3_9|b3_9
      · rcases e27 G with r2_11|b2_11
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150977562830625 0 1 7 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e13 G with r1_5|b1_5
            · exact Or.inl (fast9 158743402870800 1 5 4 6 7 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_1 G r1_11))
            · rcases e31 G with r3_7|b3_7
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 105761288570145 0 1 9 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 111669737195280 1 7 6 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_1 G r1_9))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 106172184299280 1 7 6 4 5 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_1 G r1_9))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 158546117556240 1 8 9 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_1 G r1_11))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 167333878636800 2 3 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 158699581896720 1 7 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_1 G r1_11))
                            · exact Or.inr (fast10 8811568383265 0 1 8 3 2 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 158742583998480 1 7 6 4 5 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_1 G r1_11))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 158481156306960 1 9 8 7 6 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_1 G r1_11))
                              · exact Or.inr (fast10 113537466406945 0 1 8 9 5 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                          · exact Or.inr (fast10 97044792842785 0 1 8 9 11 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 158764590331920 1 4 6 7 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_1 G r1_11))
                · exact Or.inr (fast10 6621132719905 0 1 4 5 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e7 G with r0_9|b0_9
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 53396191479585 0 1 11 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
            · rcases e54 G with r7_10|b7_10
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 92978398298145 0 1 7 10 11 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                · rcases e16 G with r1_8|b1_8
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 167497083060240 1 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 57794422666785 0 1 11 10 7 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 443321766945 0 1 7 2 3 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 57828899684385 0 1 11 10 7 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 92361564124705 0 1 5 10 11 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 131980221240865 0 1 5 4 3 2 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_0 G b0_6))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 57794531622945 0 1 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 6896009377825 0 1 5 9 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 57794563080225 0 1 11 10 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 4413523973665 0 1 8 10 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e11 G with r1_3|b1_3
                · rcases e25 G with r2_9|b2_9
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 53431377395745 0 1 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 57829419712545 0 1 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150978670113825 0 1 3 2 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 315803181840 1 3 2 9 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_1 G r1_8))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 645654607905 0 1 4 6 7 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 9159460729345 0 2 3 8 9 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 131956868142625 0 1 8 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 131943985533985 0 1 4 2 3 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 123799835246625 0 1 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 132313348322305 0 5 3 2 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 9241061508385 0 1 5 3 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 8828748117025 0 1 3 2 4 5 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · rcases e37 G with r4_7|b4_7
            · rcases e54 G with r7_10|b7_10
              · rcases e43 G with r5_7|b5_7
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 167265092056080 1 9 3 2 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 158692606878480 1 3 2 8 9 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_1 G r1_11))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150909856591905 0 1 3 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 654787814160 1 3 2 6 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 106142454054945 0 1 7 5 4 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 371313580065 0 1 4 6 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 158331157558305 0 1 3 2 7 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 150634289832720 1 3 2 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 158773214192400 1 3 2 7 6 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_1 G r1_11))
                                            · exact Or.inr (fast10 74393136424225 0 1 10 11 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 167333341896720 1 3 9 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                                    · exact Or.inr (fast10 9522788127745 0 6 7 2 3 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 132667284013825 0 6 2 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57900496541185 0 6 11 10 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132667249341985 0 1 3 5 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668087883265 0 6 7 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 93085673485825 0 6 7 10 11 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 9522786891265 0 6 7 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e54 G with r7_10|b7_10
        · rcases e43 G with r5_7|b5_7
          · rcases e51 G with r6_11|b6_11
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 92948293681185 0 1 7 10 11 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151046337134625 0 1 7 5 4 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e37 G with r4_7|b4_7
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 94766113554465 0 1 9 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 208111245345 0 1 9 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 158555026118160 1 4 9 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158837961326625 0 1 4 5 7 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 111704703893520 1 4 5 7 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 132150075850785 0 1 9 4 5 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 186251327207425 0 4 5 6 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 4916281238785 0 4 5 10 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 158699581896720 1 7 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_1 G r1_11))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 167277288095760 1 9 8 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 10411172914465 0 1 4 5 2 3 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_0 G b0_6))
                            · exact Or.inr (fast10 113911127049505 0 1 4 5 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 4834425206785 0 4 5 10 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 6896014078465 0 2 3 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 57682887770145 0 1 11 10 7 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
              · exact Or.inr (fast10 167568320123905 0 4 5 2 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
          · rcases e9 G with r0_11|b0_11
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 167415510269985 0 1 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 7986936305185 0 1 8 9 3 2 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 186333704250625 0 6 7 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e13 G with r1_5|b1_5
          · rcases e57 G with r8_11|b8_11
            · rcases e2 G with r0_4|b0_4
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150664855683105 0 1 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 111631367995425 0 1 7 6 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 88512414696225 0 1 2 3 11 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 132311635525665 0 1 7 6 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · exact Or.inr (fast10 9095036219905 0 2 3 9 8 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 9168051258145 0 1 2 3 9 8 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 9241061643265 0 4 5 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 132313348326145 0 5 2 3 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 9241061512225 0 1 5 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e47 G with r5_11|b5_11
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 150921484304400 1 7 8 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
        · exact Or.inr (fast10 3880945472545 0 1 10 2 3 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 95140408472065 0 2 3 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
end WildCycles.Offset
