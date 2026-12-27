import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_373 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (r3_10 : G.red 3 10) (b1_3 : G.blue 1 3) (r2_9 : G.red 2 9) (r0_8 : G.red 0 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e26 G with r2_10|b2_10
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 88550464841505 0 1 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e42 G with r5_6|b5_6
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 70408849601025 0 2 3 11 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 123147001235745 0 1 4 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 74287205064960 2 3 10 11 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 88550466938625 0 5 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e27 G with r2_11|b2_11
                  · rcases e51 G with r6_11|b6_11
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 106142939219745 0 1 5 6 7 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 165143505818625 0 8 9 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 158546694308865 0 8 9 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 9241063858960 1 3 2 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 95138704064545 0 1 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 95137831662625 0 1 3 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · rcases e27 G with r2_11|b2_11
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 92949115318785 0 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e41 G with r4_11|b4_11
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 88549344175905 0 1 5 4 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 76454713059105 0 1 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 160900329780225 0 10 3 2 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 92947394015745 0 2 3 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 63105954776865 0 1 11 4 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 63178974431265 0 1 11 4 5 8 9 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_0 G r0_10))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 59963196049185 0 1 11 7 6 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e20 G with r2_4|b2_4
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 62673778935585 0 1 11 4 5 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 80479102863105 0 8 9 11 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 76454715156225 0 5 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                            · exact Or.inr (fast10 113613035733025 0 1 4 8 9 11 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 9241315517200 1 3 2 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 76454716139265 0 4 5 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 654285878305 0 1 3 2 7 6 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 167342210315265 0 8 9 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 186333740212240 1 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 186332934906640 1 3 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e5 G with r0_7|b0_7
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 95147534610945 0 2 6 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 111276855926800 1 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 95140660314145 0 1 4 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 148803514147600 1 3 2 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 167342210315265 0 8 9 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 11583618429985 0 1 3 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11584692170785 0 1 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · rcases e3 G with r0_5|b0_5
                · rcases e20 G with r2_4|b2_4
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 111639087248385 0 5 4 2 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 111276856909840 1 3 9 8 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 95140656194320 1 3 2 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 113903415918625 0 1 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
          · exact Or.inr (fast10 76373285217040 1 3 2 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_1 G b1_6))
    · exact Or.inr (fast10 4834681430800 1 3 2 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
  · exact Or.inr (fast10 57611239563280 1 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_374 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (r3_10 : G.red 3 10) (b1_3 : G.blue 1 3) (r2_9 : G.red 2 9) (b0_8 : G.blue 0 8) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e23 G with r2_7|b2_7
    · rcases e14 G with r1_6|b1_6
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 70957999195920 1 6 7 11 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 158330807346465 0 1 6 7 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
          · rcases e51 G with r6_11|b6_11
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 166027388282145 0 1 6 7 2 3 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_5 G r5_10) r5_11 (r11_0 G r0_11))
              · rcases e59 G with r9_11|b9_11
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 167486595036705 0 1 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 149053669139745 0 1 6 7 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 164378112452385 0 1 6 7 10 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_9 r9_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 7324938022945 0 1 3 4 5 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · exact Or.inr (fast10 148806276685840 1 3 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
      · rcases e59 G with r9_11|b9_11
        · rcases e16 G with r1_8|b1_8
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 167140061640225 0 1 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 158619173651745 0 1 8 9 2 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
              · rcases e41 G with r4_11|b4_11
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 123435363992865 0 1 8 9 2 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 158617446081825 0 1 8 9 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 166316166112545 0 1 8 9 2 3 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 9241063862305 0 1 3 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 167415140873505 0 1 8 9 2 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 150677207068705 0 1 3 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e48 G with r6_8|b6_8
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 88615497703680 2 3 4 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 163308984349185 0 2 3 10 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 132376059482625 0 2 7 6 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                  · exact Or.inr (fast10 6005497372705 0 1 6 7 10 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
            · rcases e50 G with r6_10|b6_10
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 109505902813440 2 3 10 6 7 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 109368457109760 2 3 10 6 7 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 162729424269825 0 2 3 10 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 8797824521505 0 1 5 4 2 7 6 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_0 G r0_3))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 165135167542305 0 1 9 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 115450739696385 0 3 2 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 94560269341185 0 2 4 5 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                · exact Or.inr (fast10 11584692170785 0 1 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 75894915343120 1 3 2 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e26 G with r2_10|b2_10
                          · rcases e35 G with r3_11|b3_11
                            · rcases e24 G with r2_8|b2_8
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 165135167542305 0 1 9 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 164929009308705 0 1 4 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 164929012257825 0 1 5 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 109471543599360 2 3 10 6 7 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_2 G r2_9))
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 167423848219425 0 1 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 129743538684705 0 1 2 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                · rcases e51 G with r6_11|b6_11
                                                  · rcases e41 G with r4_11|b4_11
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 163829220655905 0 1 2 3 10 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                                                      · rcases e19 G with r1_11|b1_11
                                                        · rcases e5 G with r0_7|b0_7
                                                          · exact Or.inl (fast9 113252253303585 0 1 2 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                          · rcases e3 G with r0_5|b0_5
                                                            · exact Or.inl (fast9 146237035660065 0 1 2 3 10 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 164378968081185 0 1 2 3 10 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                                                              · rcases e57 G with r8_11|b8_11
                                                                · rcases e7 G with r0_9|b0_9
                                                                  · exact Or.inl (fast9 146855501513505 0 1 2 3 10 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                                                  · rcases e40 G with r4_10|b4_10
                                                                    · exact Or.inl (fast9 164929013613345 0 1 2 5 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                    · rcases e30 G with r3_6|b3_6
                                                                      · rcases e29 G with r3_5|b3_5
                                                                        · exact Or.inl (fast9 158331944854305 0 1 2 4 5 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                        · exact Or.inr (fast10 8067082657825 0 1 6 7 9 8 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                                                      · exact Or.inr (fast10 9523358543905 0 1 3 6 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                                · rcases e8 G with r0_10|b0_10
                                                                  · exact Or.inl (fast9 115450739688225 0 1 2 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                  · exact Or.inr (fast10 169704480243745 0 1 4 5 9 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                                        · exact Or.inr (fast10 57610702815265 0 1 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                    · rcases e8 G with r0_10|b0_10
                                                      · exact Or.inl (fast9 115450739688225 0 1 2 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                      · exact Or.inr (fast10 169623126802465 0 1 5 9 8 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 130041278758945 0 1 5 9 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 663128318785 0 3 2 1 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 663128323105 0 1 3 2 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 507938973985 0 1 6 7 4 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 516526811425 0 1 6 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 167568204931105 0 1 6 4 5 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                          · exact Or.inr (fast10 9238530533665 0 1 6 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 148459895433505 0 1 6 4 5 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · rcases e28 G with r3_4|b3_4
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 167349111386625 0 2 9 8 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 167126645502465 0 2 7 6 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 123559921059105 0 1 5 4 2 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 129744673985025 0 2 5 4 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 113252001657345 0 2 3 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 9940824896545 0 1 3 2 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 158909498414625 0 1 5 4 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 158619140555265 0 2 8 9 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 158553021572385 0 1 9 8 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 127033328083200 2 3 10 7 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e21 G with r2_5|b2_5
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 52778261498145 0 1 11 3 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                              · rcases e7 G with r0_9|b0_9
                                                · exact Or.inl (fast9 53429399799585 0 1 11 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e26 G with r2_10|b2_10
                                                  · rcases e51 G with r6_11|b6_11
                                                    · rcases e52 G with r7_8|b7_8
                                                      · exact Or.inl (fast9 53357993855265 0 1 11 5 4 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                      · rcases e57 G with r8_11|b8_11
                                                        · rcases e3 G with r0_5|b0_5
                                                          · exact Or.inl (fast9 52777977411105 0 1 11 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                          · rcases e33 G with r3_9|b3_9
                                                            · exact Or.inl (fast9 53291958757665 0 1 11 5 4 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                            · exact Or.inr (fast10 6895446863905 0 1 3 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 149161617129505 0 1 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 93085741023265 0 1 7 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 6223517135905 0 1 3 2 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 9940824896545 0 1 3 2 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 57837481295905 0 1 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 76527836803105 0 1 3 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 95221441626145 0 1 5 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 158553021572385 0 1 9 8 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 88551073194240 2 3 4 5 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8))
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 88615749361920 2 3 4 5 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                                              · rcases e7 G with r0_9|b0_9
                                                · exact Or.inl (fast9 53429399799585 0 1 11 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e41 G with r4_11|b4_11
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 52778578037025 0 1 11 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                      · rcases e57 G with r8_11|b8_11
                                                        · rcases e53 G with r7_9|b7_9
                                                          · exact Or.inl (fast9 88551324852480 2 3 4 5 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                                          · rcases e3 G with r0_5|b0_5
                                                            · exact Or.inl (fast9 52777977411105 0 1 11 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                            · rcases e33 G with r3_9|b3_9
                                                              · exact Or.inl (fast9 53291958757665 0 1 11 5 4 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                              · exact Or.inr (fast10 6895698522145 0 1 3 9 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 149161365471265 0 1 5 4 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 728087606305 0 1 3 2 6 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 95286117793825 0 1 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 57837732954145 0 1 11 10 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 9940573238305 0 1 3 2 5 4 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 167569127637025 0 1 7 4 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 6159092626465 0 1 3 2 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 76527836803105 0 1 3 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e35 G with r3_11|b3_11
                              · rcases e37 G with r4_7|b4_7
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 129744522991905 0 1 5 4 3 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 53328046524705 0 1 11 5 4 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 53221087855905 0 1 11 3 2 9 8 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_0 G r0_4))
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 52778827606305 0 1 11 5 4 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 62673777952545 0 1 11 5 4 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 11429066847265 0 1 3 2 8 9 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 298939741825 0 4 5 9 8 2 3 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 186178383323920 1 3 2 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 436383265825 0 1 3 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 76527836803105 0 1 3 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 150654742377505 0 1 3 2 8 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (fast10 94601077077025 0 1 3 2 11 10 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                · rcases e27 G with r2_11|b2_11
                  · rcases e5 G with r0_7|b0_7
                    · rcases e22 G with r2_6|b2_6
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 158910088807425 0 7 6 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 73669834843905 0 3 10 11 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 6005245714465 0 1 7 6 10 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                      · exact Or.inr (fast10 662306252065 0 1 7 6 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 9241315520545 0 1 3 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 150676915447585 0 1 7 6 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
    · exact Or.inr (fast10 662876664865 0 1 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e50 G with r6_10|b6_10
    · rcases e30 G with r3_6|b3_6
      · rcases e59 G with r9_11|b9_11
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 158619702158625 0 1 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
          · rcases e43 G with r5_7|b5_7
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 88614896083200 2 3 6 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 167127214682145 0 1 4 5 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 158910910575105 0 2 3 6 7 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 158880846262785 0 2 3 6 7 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_0 G r0_11))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 158537820951585 0 1 9 2 3 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 111568553521665 0 2 3 6 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 60474586597665 0 1 11 5 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 149053992088065 0 2 3 5 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · exact Or.inr (fast10 662306125345 0 1 7 6 4 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 57885012262945 0 1 11 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 60474586597665 0 1 11 5 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 663413404705 0 1 3 2 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 151157085647905 0 1 3 2 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
      · exact Or.inr (fast10 662306248225 0 1 7 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 9241315517200 1 3 2 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))

theorem b910_375 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (b3_10 : G.blue 3 10) (r1_2 : G.red 1 2) (r0_3 : G.red 0 3) (r2_6 : G.red 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e58 G with r9_10|b9_10
    · exact Or.inl (fast9 113839517467425 0 1 2 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
    · rcases e21 G with r2_5|b2_5
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 158546693195265 0 8 9 4 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
        · rcases e40 G with r4_10|b4_10
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 113289762177825 0 1 2 6 7 11 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_0 G r0_8))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 113251116909345 0 1 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 111052691116545 0 2 5 4 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                · exact Or.inr (fast10 7177773862945 0 1 7 6 3 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · rcases e11 G with r1_3|b1_3
            · rcases e3 G with r0_5|b0_5
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 131943099282465 0 1 3 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 158482268685825 0 9 8 4 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 150643662669105 0 8 1 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_1 G r1_8) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 150849821103105 0 8 9 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 7259087468560 1 7 6 4 5 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 111712695435280 1 7 6 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 158692716590625 0 1 3 8 9 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 11477031688225 0 1 7 6 4 5 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11511391424545 0 1 7 6 4 5 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_0 G b0_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e25 G with r2_9|b2_9
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 158628292092705 0 1 2 9 8 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 8423309934625 0 1 7 6 4 5 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 8384655231265 0 1 7 6 4 5 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 130430449242145 0 1 7 6 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
              · rcases e30 G with r3_6|b3_6
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 105555134092065 0 1 2 5 4 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                  · exact Or.inr (fast10 113903415918625 0 1 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                · exact Or.inr (fast10 7177773862945 0 1 7 6 3 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
            · rcases e57 G with r8_11|b8_11
              · rcases e26 G with r2_10|b2_10
                · rcases e5 G with r0_7|b0_7
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 92949115306785 0 1 2 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 105584600285985 0 1 2 6 7 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 141181288710945 0 1 2 6 7 9 8 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 106134346175265 0 1 2 6 7 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 140777560081185 0 1 2 6 7 4 5 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 88186824951585 0 1 9 8 11 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 92360713765665 0 1 2 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 70958600816385 0 4 5 11 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 6896266715920 1 3 2 9 8 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                                        · exact Or.inr (fast10 76556054962960 1 3 2 11 10 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_1 G b1_9))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 123147859084065 0 1 2 3 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 140778127164705 0 1 4 5 2 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                          · rcases e42 G with r5_6|b5_6
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 88186825999905 0 1 9 8 11 2 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_2 G r2_11) r2_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 140778128278305 0 1 2 4 5 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                                · exact Or.inr (fast10 8066821687585 0 1 7 6 9 8 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_0 G b0_4))
                                            · exact Or.inr (fast10 4833861578785 0 1 3 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 130041275625505 0 1 3 9 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 95137830679585 0 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 74249940639760 1 3 10 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 106143410357025 0 1 2 5 4 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 4833862561825 0 1 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 113903415918625 0 1 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 4834681434145 0 1 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 4834681430800 1 3 2 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 74103913979920 1 3 10 11 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
      · rcases e17 G with r1_9|b1_9
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 106142936081265 0 3 2 6 7 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158555277645345 0 1 9 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
            · exact Or.inr (fast10 185852417570320 1 7 6 4 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_1 G b1_11))
        · exact Or.inr (fast10 9522535233040 1 7 6 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
  · rcases e59 G with r9_11|b9_11
    · rcases e21 G with r2_5|b2_5
      · rcases e40 G with r4_10|b4_10
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 106069921665825 0 1 2 6 7 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
          · rcases e19 G with r1_11|b1_11
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 53072918648865 0 1 11 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 57174745519905 0 1 11 10 4 5 2 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_3 G r3_6) (r3_0 G r0_3))
                · rcases e47 G with r5_11|b5_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 115450138067745 0 1 2 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 11511391424545 0 1 7 6 4 5 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 129786203164705 0 1 7 6 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 186260439466000 1 7 6 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e30 G with r3_6|b3_6
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 88404445896960 2 3 6 7 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
            · rcases e47 G with r5_11|b5_11
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 158331943740705 0 1 4 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e25 G with r2_9|b2_9
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 158619702158625 0 1 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 106069921665825 0 1 2 6 7 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 158331377763105 0 1 2 3 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 158911189500705 0 1 2 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 158331943871265 0 1 2 5 4 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 151139983049505 0 1 2 3 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 106207367922465 0 1 2 6 7 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 106173008708385 0 1 2 6 7 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                                        · rcases e54 G with r7_10|b7_10
                                          · exact Or.inl (fast9 149054239556385 0 1 2 3 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                          · rcases e27 G with r2_11|b2_11
                                            · rcases e20 G with r2_4|b2_4
                                              · exact Or.inl (fast9 105555135075105 0 1 2 4 5 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 5060285650465 0 1 7 10 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 113294946026785 0 1 4 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 105555135075105 0 1 2 4 5 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 9522815268385 0 1 7 6 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 11511391424545 0 1 7 6 4 5 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 186260439466000 1 7 6 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 7259367503905 0 1 7 6 4 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 130404678172705 0 1 7 6 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 7259376013345 0 1 7 6 3 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 9939433391905 0 1 7 6 4 5 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
    · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_376 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (b3_10 : G.blue 3 10) (r1_2 : G.red 1 2) (r0_3 : G.red 0 3) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e3 G with r0_5|b0_5
    · rcases e8 G with r0_10|b0_10
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 150635078222385 0 2 1 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 158331941643585 0 5 4 1 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
          · rcases e41 G with r4_11|b4_11
            · rcases e6 G with r0_8|b0_8
              · rcases e49 G with r6_9|b6_9
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 158765731037985 0 1 2 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 88551068803905 0 3 2 1 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 186260439466000 1 7 6 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 113838108517185 0 3 2 1 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 123147006780225 0 3 2 1 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 158701306528545 0 1 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 123370335635745 0 1 9 8 6 7 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 105593789743905 0 1 2 4 5 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 123164186641185 0 1 2 8 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 95283887437840 1 6 4 5 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e53 G with r7_9|b7_9
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 141173159707425 0 1 2 3 8 9 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 76456692744225 0 1 4 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 123490520285985 0 1 2 3 9 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 158838633530145 0 1 2 4 5 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 111640963982145 0 3 2 1 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 106143410357025 0 1 2 5 4 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 11648544044560 1 7 6 4 5 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                                · exact Or.inr (fast10 186260439466000 1 7 6 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_1 G b1_11))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 158544431629665 0 8 9 3 2 1 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 150634974373185 0 5 4 1 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 88184275310625 0 1 9 8 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 123798143968065 0 3 2 1 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 148472730108705 0 1 2 3 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                            · exact Or.inr (fast10 8384658564385 0 1 7 6 2 3 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 9522821558305 0 1 7 6 4 5 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 123147607417665 0 3 2 1 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 113547023517985 0 1 7 9 8 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 150634974369345 0 5 4 1 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 150995749504545 0 1 4 8 9 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 74249940639760 1 3 10 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                                    · exact Or.inr (fast10 130038901580560 1 3 2 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_1 G b1_6))
                                · exact Or.inr (fast10 113905272889600 2 3 6 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
                          · exact Or.inr (fast10 7176950797345 0 1 6 2 3 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 70957157013105 0 5 4 11 3 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 151004339249985 0 3 2 1 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 57747573448960 2 3 11 10 8 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                      · exact Or.inr (fast10 9522534250000 1 7 6 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
              · rcases e59 G with r9_11|b9_11
                · rcases e20 G with r2_4|b2_4
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 123579103986465 0 1 2 3 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 151139904652065 0 1 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 73668631226145 0 1 10 11 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 662339798305 0 1 7 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 3960069375265 0 1 10 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 662306248225 0 1 7 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 149096367154465 0 1 7 6 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
            · rcases e16 G with r1_8|b1_8
              · rcases e7 G with r0_9|b0_9
                · rcases e17 G with r1_9|b1_9
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 150931425460785 0 2 1 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 150995849970225 0 2 1 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 150634974369345 0 5 4 1 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 74185517113360 1 3 10 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 74185517113600 2 3 10 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                  · exact Or.inr (fast10 130430164030480 1 7 6 2 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_1 G b1_9))
                · exact Or.inr (fast10 130430449242145 0 1 7 6 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 111712695435280 1 7 6 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
      · rcases e32 G with r3_8|b3_8
        · rcases e57 G with r8_11|b8_11
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 105576613823265 0 1 2 3 8 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
            · rcases e25 G with r2_9|b2_9
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 105576480129825 0 1 2 3 8 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                · rcases e35 G with r3_11|b3_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 113271182476065 0 1 2 3 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 158763468425025 0 5 4 1 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 11283002202145 0 1 8 9 5 4 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169325702186785 0 1 7 4 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 11477031688225 0 1 7 6 4 5 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 169841065787425 0 1 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 11511391424545 0 1 7 6 4 5 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_0 G b0_10))
    · exact Or.inr (fast10 8350299350305 0 1 7 6 2 3 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
  · exact Or.inr (fast10 6896261167120 1 4 5 9 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_377 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (r2_8 : G.red 2 8) (r1_7 : G.red 1 7) (r3_5 : G.red 3 5) (b6_9 : G.blue 6 9) (b6_8 : G.blue 6 8) (r0_10 : G.red 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · exact Or.inl (fast9 151139902440705 0 4 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e51 G with r6_11|b6_11
    · exact Or.inl (fast9 150634824351825 0 4 5 3 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_1 G r1_3) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e20 G with r2_4|b2_4
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 297167058465 0 1 7 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e18 G with r1_10|b1_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 150663162312225 0 1 3 5 4 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 10475429770785 0 1 3 5 4 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
              · rcases e23 G with r2_7|b2_7
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 150633904960545 0 1 7 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 9897622451745 0 1 3 5 4 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 75868721543265 0 4 5 11 10 1 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10) r1_3 (r3_2 G) r2_7 (r7_0 G r0_7))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e16 G with r1_8|b1_8
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 129743454806865 0 3 2 7 1 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_1 G r1_7) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 57611239563265 0 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 167416337661985 0 1 8 9 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 97266664751905 0 1 2 3 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 9897587656065 0 4 5 3 2 6 7 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_0 G r0_10))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 654450177825 0 1 3 5 4 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 57610987905280 2 3 11 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e12 G with r1_4|b1_4
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 150634706912625 0 4 5 3 2 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 9897876206625 0 1 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 9927821317665 0 1 4 5 3 2 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 57885012262945 0 1 11 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 62300480357665 0 1 11 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 53137476397345 0 1 11 8 9 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 88650679543585 0 1 4 5 11 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 88650681893665 0 1 2 3 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                · rcases e35 G with r3_11|b3_11
                  · rcases e32 G with r3_8|b3_8
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 150658866246945 0 1 5 4 2 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 150783423509505 0 9 8 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 92787021717760 2 3 8 10 11 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                  · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
          · rcases e27 G with r2_11|b2_11
            · rcases e6 G with r0_8|b0_8
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 150633970689825 0 1 7 6 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 151002463487745 0 4 5 3 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 150658867345185 0 1 3 5 4 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e4 G with r0_6|b0_6
                        · rcases e23 G with r2_7|b2_7
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 589222597665 0 1 7 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 105555419281185 0 1 3 5 4 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 150633903965985 0 1 7 3 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 150633937135425 0 6 7 1 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169687583514640 1 5 4 8 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 148668837863680 2 3 9 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 74111180603425 0 1 10 11 7 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 109214452744225 0 1 10 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e30 G with r3_6|b3_6
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 39533893665 0 1 7 6 3 5 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
                · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e3 G with r0_5|b0_5
                · rcases e7 G with r0_9|b0_9
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 653645866785 0 1 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 186333991870720 2 3 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 74354601256225 0 1 10 11 2 3 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 109214452744225 0 1 10 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e30 G with r3_6|b3_6
        · rcases e18 G with r1_10|b1_10
          · rcases e5 G with r0_7|b0_7
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 150633972191265 0 1 7 6 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 509225354625 0 4 5 3 2 8 9 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_0 G r0_7))
                · rcases e35 G with r3_11|b3_11
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 297167058465 0 1 7 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 9897587659905 0 4 5 2 3 6 7 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_0 G r0_10))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e33 G with r3_9|b3_9
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 150664030213665 0 1 7 6 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e10 G with r1_2|b1_2
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 150993877623585 0 1 2 8 9 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 6957856027425 0 1 2 8 9 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 363334755105 0 1 2 8 9 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 363200938785 0 1 2 8 9 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 26651227425 0 1 7 6 2 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_3 G r3_8) r3_5 (r5_4 G) (r4_0 G r0_4))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 94560301760625 0 4 5 3 11 10 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 111274189326625 0 1 9 8 10 11 4 5 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_0 G b0_6))
                                          · exact Or.inr (fast10 148860691882240 2 3 8 6 7 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                                      · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                                · exact Or.inr (fast10 132668942713360 1 2 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 144398791287040 2 3 10 8 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                          · exact Or.inr (fast10 148667166695680 2 3 9 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                        · exact Or.inr (fast10 105760692873505 0 1 9 6 7 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e54 G with r7_10|b7_10
                      · rcases e4 G with r0_6|b0_6
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 113273470989345 0 1 3 2 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 8132671583265 0 1 3 2 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 6598488044145 0 2 3 6 7 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 106280981320720 1 5 4 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 140946235029025 0 1 9 5 4 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 59954867872000 2 3 11 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 57610702823680 2 3 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 150634790797425 0 4 5 3 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e7 G with r0_9|b0_9
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 653912074065 0 4 5 7 1 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e35 G with r3_11|b3_11
                · rcases e1 G with r0_3|b0_3
                  · rcases e33 G with r3_9|b3_9
                    · rcases e10 G with r1_2|b1_2
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 360903697185 0 1 2 8 9 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 111051555827745 0 1 7 6 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 19736654625 0 1 2 8 4 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 94575188865825 0 1 2 8 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 r8_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 6957856027425 0 1 2 8 9 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 360936014625 0 1 2 8 9 4 5 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_0 G r0_6))
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 148794847617825 0 1 2 8 9 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 363201061665 0 1 2 8 9 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                                              · rcases e6 G with r0_8|b0_8
                                                · rcases e9 G with r0_11|b0_11
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 10256389792545 0 1 2 8 9 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · rcases e54 G with r7_10|b7_10
                                                        · exact Or.inl (fast9 167144927023905 0 1 2 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e31 G with r3_7|b3_7
                                                          · rcases e53 G with r7_9|b7_9
                                                            · exact Or.inl (fast9 362396873505 0 1 2 8 9 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                            · rcases e28 G with r3_4|b3_4
                                                              · rcases e46 G with r5_10|b5_10
                                                                · exact Or.inl (fast9 167142955045665 0 1 2 8 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                                · rcases e47 G with r5_11|b5_11
                                                                  · exact Or.inl (fast9 150650280629025 0 1 2 8 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                                                  · rcases e17 G with r1_9|b1_9
                                                                    · exact Or.inl (fast9 436090319985 0 4 3 2 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                                                                    · rcases e22 G with r2_6|b2_6
                                                                      · exact Or.inl (fast9 26652210465 0 1 7 6 2 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                                      · rcases e13 G with r1_5|b1_5
                                                                        · exact Or.inl (fast9 654180509505 0 4 5 1 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                        · exact Or.inr (fast10 169841883546640 1 5 4 2 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                                                              · rcases e27 G with r2_11|b2_11
                                                                · exact Or.inl (fast9 151003265517345 0 1 7 3 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 186334560067840 2 3 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                                          · exact Or.inr (fast10 167569027375360 2 3 7 6 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
                                                      · exact Or.inr (fast10 113813757763840 2 3 8 6 7 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                                                  · exact Or.inr (fast10 179810222866465 0 1 10 6 7 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                                · exact Or.inr (fast10 144698864238625 0 1 10 6 7 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 109368467587105 0 1 10 6 7 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 74321630789665 0 1 10 11 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                · exact Or.inr (fast10 109214703427840 2 3 10 8 9 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                          · exact Or.inr (fast10 74039458005025 0 1 10 11 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 169906058494480 1 2 4 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 111276287729920 2 3 9 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                  · exact Or.inr (fast10 3317417158945 0 1 10 8 6 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 57610702823680 2 3 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 30946186785 0 1 7 6 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 74394580221985 0 1 10 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 95138954748160 2 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))

theorem b910_378 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (r2_8 : G.red 2 8) (r1_7 : G.red 1 7) (r3_5 : G.red 3 5) (_b6_9 : G.blue 6 9) (b6_8 : G.blue 6 8) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e16 G with r1_8|b1_8
    · rcases e58 G with r9_10|b9_10
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 167632576857360 1 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
        · exact Or.inr (fast10 169696427180065 0 1 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e20 G with r2_4|b2_4
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 297167058465 0 1 7 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 53072919885345 0 1 11 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e30 G with r3_6|b3_6
              · rcases e13 G with r1_5|b1_5
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 57176048105505 0 1 11 10 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 57174696421665 0 1 11 10 6 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 580693612065 0 1 7 6 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 443254659105 0 1 7 6 3 9 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 14336750625 0 1 8 2 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 30946186785 0 1 7 6 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 167351913160960 2 3 9 8 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                · exact Or.inr (fast10 134730527014945 0 1 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
              · rcases e10 G with r1_2|b1_2
                · rcases e27 G with r2_11|b2_11
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 113252251215120 1 3 5 4 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 73669016093265 0 2 10 11 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 87961811645985 0 1 7 6 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 53210358838305 0 1 11 2 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 53429399933985 0 1 11 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 57200383333665 0 1 11 10 2 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                    · rcases e21 G with r2_5|b2_5
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 167559562536720 1 3 5 4 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_1 G r1_11))
                                        · exact Or.inr (fast10 169601939153665 0 3 2 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 11585511039745 0 3 2 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e21 G with r2_5|b2_5
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 75879196227105 0 1 8 11 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                        · rcases e23 G with r2_7|b2_7
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 371668944705 0 4 5 1 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e14 G with r1_6|b1_6
                                              · rcases e54 G with r7_10|b7_10
                                                · exact Or.inl (fast9 5498691221025 0 1 6 7 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e7 G with r0_9|b0_9
                                                    · exact Or.inl (fast9 654532806465 0 4 5 1 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                    · rcases e18 G with r1_10|b1_10
                                                      · rcases e31 G with r3_7|b3_7
                                                        · exact Or.inl (fast9 14588408865 0 1 8 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e25 G with r2_9|b2_9
                                                          · rcases e35 G with r3_11|b3_11
                                                            · exact Or.inl (fast9 111050733745185 0 1 6 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                            · exact Or.inr (fast10 169477099782145 0 9 8 4 5 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 111769067987200 2 3 6 7 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9))
                                                      · exact Or.inr (fast10 74394579238945 0 1 10 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 148668586205440 2 3 9 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                                              · exact Or.inr (fast10 169833799155745 0 1 6 5 4 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 167570889253120 2 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                                      · exact Or.inr (fast10 113628789940480 2 3 6 7 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                                    · exact Or.inr (fast10 169558988357665 0 1 9 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 134730527014945 0 1 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 134730527997985 0 1 4 5 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e32 G with r3_8|b3_8
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 148451255269665 0 1 3 8 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 113266886522145 0 1 3 8 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 75896376091425 0 1 2 11 10 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 19483997985 0 1 3 8 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 18916914465 0 1 3 8 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e12 G with r1_4|b1_4
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 92359791048225 0 1 7 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 87961811645985 0 1 7 6 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 31197848865 0 1 6 7 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 443464360785 0 3 2 7 1 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_1 G r1_7) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 9238530533665 0 1 6 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 134730527997985 0 1 4 5 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 167570889253120 2 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 23780082465 0 1 2 3 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 105576856634145 0 1 2 3 8 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 113273320588065 0 1 2 3 8 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_0 G r0_4))
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 113271181493025 0 1 2 3 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 87989123822625 0 1 3 2 11 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                                            · exact Or.inr (fast10 6806068102945 0 1 9 5 4 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 99181112887585 0 1 9 8 11 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11203007318305 0 1 9 5 4 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169614824055040 2 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                        · exact Or.inr (fast10 169833800147200 2 3 6 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e17 G with r1_9|b1_9
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 362665288545 0 3 2 8 9 1 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 289751499345 0 2 8 9 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 148846442490145 0 1 6 4 5 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 169531054323745 0 1 9 5 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 186334527627520 2 3 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 11583618433825 0 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · rcases e30 G with r3_6|b3_6
          · rcases e34 G with r3_10|b3_10
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 580693612065 0 1 7 6 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e13 G with r1_5|b1_5
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 517093738785 0 1 5 3 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 111566073645345 0 1 5 3 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 14873613345 0 1 8 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e10 G with r1_2|b1_2
                          · rcases e35 G with r3_11|b3_11
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 8057367651105 0 1 2 8 9 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 123506088567585 0 1 2 8 9 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 40100853825 0 4 5 1 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 167560146351120 1 7 6 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_1 G r1_11))
                                    · exact Or.inr (fast10 169541808489985 0 8 9 5 4 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 57747825107200 2 3 11 10 8 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                          · exact Or.inr (fast10 11649684865825 0 1 2 4 5 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 76100505575680 2 3 9 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 169696426197025 0 1 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 74248552587520 2 3 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
          · exact Or.inr (fast10 95138954748160 2 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
    · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 64361250291745 0 1 11 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))

theorem b910_379 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (r2_8 : G.red 2 8) (r1_7 : G.red 1 7) (b3_5 : G.blue 3 5) (r2_9 : G.red 2 9) (r2_4 : G.red 2 4) (b5_6 : G.blue 5 6) (r0_9 : G.red 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 111081612183585 0 1 7 6 10 11 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
    · rcases e59 G with r9_11|b9_11
      · exact Or.inl (fast9 111532583749665 0 1 7 6 10 11 9 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_4 (r4_0 G r0_4))
      · rcases e26 G with r2_10|b2_10
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 111051554687265 0 1 7 6 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 5499546842145 0 1 3 2 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 111670022572065 0 1 7 6 10 11 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10047941792865 0 9 8 2 3 1 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e16 G with r1_8|b1_8
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 6116912597025 0 1 7 6 10 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 6152372892705 0 1 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e13 G with r1_5|b1_5
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 4399749997425 0 3 2 10 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 169906309177345 0 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11036041560865 0 1 2 3 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 134730527023360 2 3 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
  · rcases e51 G with r6_11|b6_11
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 94558880270625 0 1 7 6 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 95039909333025 0 1 7 6 11 10 9 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) r2_4 (r4_0 G r0_4))
        · rcases e6 G with r0_8|b0_8
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 88000464095265 0 1 7 6 11 5 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 94597527570465 0 1 7 6 11 10 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
              · rcases e27 G with r2_11|b2_11
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 87962918925345 0 1 3 2 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 88000466191905 0 1 7 6 11 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 94558873024545 0 1 7 6 11 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 71022166435185 0 7 6 11 2 3 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150634821206865 0 4 2 3 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 88614637696545 0 1 7 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 95211707434785 0 1 7 6 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 169614824055040 2 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                        · exact Or.inr (fast10 167128574870305 0 1 2 3 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                · rcases e52 G with r7_8|b7_8
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 92395316197665 0 1 3 10 11 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                    · exact Or.inr (fast10 179583729475840 2 3 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11))
                  · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e18 G with r1_10|b1_10
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 74321808590625 0 1 10 11 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e13 G with r1_5|b1_5
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 88614637692705 0 1 7 6 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                · exact Or.inr (fast10 9459249202465 0 1 5 3 2 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e16 G with r1_8|b1_8
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 653912074065 0 4 5 7 1 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e27 G with r2_11|b2_11
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 113537469449505 0 1 8 9 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 71021582509425 0 4 5 11 2 3 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 654529676145 0 4 2 3 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e8 G with r0_10|b0_10
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 151003332609825 0 1 7 6 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 151066887980865 0 4 5 1 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 150856431462225 0 4 9 8 1 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_1 G r1_8) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 151067723564865 0 6 7 1 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 148806024036385 0 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e39 G with r4_9|b4_9
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 581264028225 0 2 3 1 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 92939603215905 0 1 7 10 11 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 581230469985 0 3 2 6 7 1 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 654281148225 0 4 5 1 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 130041026486305 0 1 5 9 8 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                                · exact Or.inr (fast10 169550368079905 0 1 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e13 G with r1_5|b1_5
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 92938797921825 0 1 3 10 11 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 95146410980385 0 1 3 2 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 113838108456225 0 1 3 4 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                          · rcases e23 G with r2_7|b2_7
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 371665942305 0 1 3 4 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 590138848545 0 1 3 4 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                · rcases e12 G with r1_4|b1_4
                                                  · rcases e18 G with r1_10|b1_10
                                                    · exact Or.inl (fast9 74255690065185 0 1 10 11 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e5 G with r0_7|b0_7
                                                      · exact Or.inl (fast9 653376448305 0 7 1 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_1 G r1_7) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                      · exact Or.inr (fast10 3662153807905 0 1 10 8 9 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 169327060014625 0 1 4 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 167635345219840 2 3 5 4 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                                      · exact Or.inr (fast10 169541808182785 0 8 9 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 148806025027840 2 3 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 132302173201185 0 1 2 8 9 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 76308684552225 0 1 3 11 10 9 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 74247100261665 0 1 10 11 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                              · rcases e1 G with r0_3|b0_3
                                                · rcases e34 G with r3_10|b3_10
                                                  · exact Or.inl (fast9 95210835309345 0 1 2 4 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e52 G with r7_8|b7_8
                                                    · exact Or.inl (fast9 141099071534625 0 1 7 8 9 2 3 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                                    · exact Or.inr (fast10 11649934181665 0 1 5 3 2 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                                · exact Or.inr (fast10 5940077439265 0 1 5 4 10 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 99610612989985 0 1 5 4 11 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 11648038630945 0 1 5 4 6 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169621247264545 0 1 5 9 8 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169696425951265 0 1 5 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169533218248225 0 1 9 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e14 G with r1_6|b1_6
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 654281147505 0 4 5 2 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 95138955731200 2 3 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                          · exact Or.inr (fast10 99545587843105 0 1 6 7 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 148806275703040 2 3 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 169327061254945 0 1 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e28 G with r3_4|b3_4
            · rcases e39 G with r4_9|b4_9
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 580693612065 0 1 7 6 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 371665941105 0 2 3 4 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 74320119727905 0 1 10 11 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 74307229742625 0 1 10 11 8 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 74247100257825 0 1 10 11 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 653376448305 0 7 1 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_1 G r1_7) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 3951374460705 0 1 10 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 57763015644705 0 1 11 10 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 179583729475840 2 3 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11))
                                        · exact Or.inr (fast10 113911718233345 0 7 6 3 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 57611239063585 0 1 11 10 8 9 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 132150393329185 0 1 9 5 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 167128574870305 0 1 2 3 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 130038895777825 0 1 5 9 8 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 640823096865 0 1 7 6 8 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 74255864718625 0 1 10 11 2 3 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 183990362579200 2 3 5 4 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
            · exact Or.inr (fast10 183990363562240 2 3 4 5 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
      · rcases e8 G with r0_10|b0_10
        · rcases e27 G with r2_11|b2_11
          · rcases e5 G with r0_7|b0_7
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 151067757119265 0 1 7 6 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 151003332609825 0 1 7 6 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 653912074065 0 4 5 7 1 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 151066889094945 0 1 4 5 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 111703513827105 0 1 4 5 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 106205956814625 0 1 3 4 5 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 653707859745 0 1 7 6 3 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 151002460469025 0 1 3 4 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 653674243905 0 6 7 1 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 150922909253665 0 1 8 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e1 G with r0_3|b0_3
                              · rcases e22 G with r2_6|b2_6
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 150633973155105 0 1 7 6 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 654280165185 0 5 4 1 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 92387296687905 0 1 3 10 11 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 92773843744545 0 1 3 10 11 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e23 G with r2_7|b2_7
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 94560550351905 0 1 4 2 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 88250432192545 0 1 8 9 11 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 289468417825 0 1 8 9 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 113264002957345 0 1 8 6 7 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 113904047038720 2 3 4 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                              · exact Or.inr (fast10 113264000868385 0 1 8 6 7 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                            · exact Or.inr (fast10 150678027907600 1 2 3 4 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e22 G with r2_6|b2_6
                        · rcases e9 G with r0_11|b0_11
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 92389050496545 0 1 3 10 11 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 4400602298145 0 1 3 10 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 10403283240225 0 1 7 6 2 8 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_0 G r0_10))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 167277785777265 0 9 8 2 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 169696426082320 1 4 5 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 186334308401185 0 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 150678025684240 1 4 5 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                      · exact Or.inr (fast10 111714115928080 1 4 5 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 167416337661985 0 1 8 9 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
          · rcases e4 G with r0_6|b0_6
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 225636935025 0 4 9 8 2 3 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 183990362579200 2 3 5 4 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
            · exact Or.inr (fast10 141027840124705 0 1 8 9 5 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_380 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (r2_8 : G.red 2 8) (r1_7 : G.red 1 7) (b3_5 : G.blue 3 5) (r2_9 : G.red 2 9) (r2_4 : G.red 2 4) (b5_6 : G.blue 5 6) (b0_9 : G.blue 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · rcases e1 G with r0_3|b0_3
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 289466286705 0 2 8 9 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
      · rcases e26 G with r2_10|b2_10
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 73668982538865 0 2 10 11 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 225041777265 0 2 9 8 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e18 G with r1_10|b1_10
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 94845771776625 0 2 8 9 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 94781347267185 0 2 9 8 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e27 G with r2_11|b2_11
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 57176308122225 0 2 11 10 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 74109669672225 0 1 10 11 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 130030143866145 0 1 8 9 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 57543980810865 0 2 11 10 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 436093454145 0 4 5 1 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 289751500065 0 1 8 9 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 113250579055905 0 1 7 6 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 443727255585 0 1 5 4 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                                · rcases e19 G with r1_11|b1_11
                                                  · rcases e30 G with r3_6|b3_6
                                                    · exact Or.inl (fast9 290028348705 0 1 8 9 2 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                    · rcases e14 G with r1_6|b1_6
                                                      · exact Or.inl (fast9 298618266465 0 3 2 9 8 1 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                      · exact Or.inr (fast10 132668911255585 0 1 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 62299665989665 0 1 11 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · rcases e19 G with r1_11|b1_11
                                                · rcases e14 G with r1_6|b1_6
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 111051807457905 0 2 6 7 10 11 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e17 G with r1_9|b1_9
                                                      · rcases e53 G with r7_9|b7_9
                                                        · exact Or.inl (fast9 370500239985 0 2 6 7 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e52 G with r7_8|b7_8
                                                          · exact Or.inl (fast9 434924749425 0 2 6 7 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                                                          · rcases e21 G with r2_5|b2_5
                                                            · rcases e5 G with r0_7|b0_7
                                                              · exact Or.inl (fast9 436345112385 0 4 5 1 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                              · rcases e34 G with r3_10|b3_10
                                                                · rcases e41 G with r4_11|b4_11
                                                                  · exact Or.inl (fast9 131941451338785 0 1 6 2 5 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                                  · rcases e32 G with r3_8|b3_8
                                                                    · exact Or.inl (fast9 111063568303905 0 1 8 3 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                                    · exact Or.inr (fast10 93085672833025 0 6 7 10 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                                · exact Or.inr (fast10 149160763613185 0 6 7 4 5 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                            · rcases e34 G with r3_10|b3_10
                                                              · rcases e32 G with r3_8|b3_8
                                                                · exact Or.inl (fast9 129965710989345 0 1 9 8 3 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                                                                · exact Or.inr (fast10 93085671393025 0 6 7 10 11 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                              · exact Or.inr (fast10 149159957193985 0 6 4 5 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 167351158177825 0 1 9 8 5 4 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 132668911255585 0 1 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 62300233203745 0 1 11 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e37 G with r4_7|b4_7
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 75868316013345 0 1 2 11 10 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 443727255585 0 1 5 4 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                                · rcases e19 G with r1_11|b1_11
                                                  · exact Or.inl (fast9 132237748675425 0 3 2 9 8 1 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 53503573653025 0 1 11 7 6 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 113904046055680 2 3 5 4 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                                          · exact Or.inr (fast10 149159958430465 0 6 2 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 167635345219840 2 3 5 4 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                                · exact Or.inr (fast10 132668943695905 0 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 93060794417185 0 1 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 4399498339185 0 3 2 10 7 6 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 141463393691425 0 1 6 4 5 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 184272974782720 2 3 5 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                    · exact Or.inr (fast10 159019139744545 0 1 2 3 5 4 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_0 G b0_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 76381698995745 0 1 3 11 10 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                  · exact Or.inr (fast10 74393269522465 0 1 10 11 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 74394579238945 0 1 10 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e38 G with r4_8|b4_8
          · rcases e19 G with r1_11|b1_11
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 57543972329505 0 1 11 10 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
              · rcases e14 G with r1_6|b1_6
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 225895055985 0 2 9 8 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 9522535229185 0 7 6 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 9521998358305 0 1 6 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57861958296865 0 1 11 10 2 3 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 169760850714880 2 3 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
    · exact Or.inr (fast10 132668942721025 0 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_381 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (r2_8 : G.red 2 8) (b1_7 : G.blue 1 7) (_r0_11 : G.red 0 11) (r2_5 : G.red 2 5) (r0_6 : G.red 0 6) (b9_10 : G.blue 9 10) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · exact Or.inl (fast9 113251999437825 0 4 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
  · rcases e59 G with r9_11|b9_11
    · exact Or.inl (fast9 70738120357665 0 1 3 11 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
    · rcases e6 G with r0_8|b0_8
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 75904964769825 0 1 3 11 10 4 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_0 G r0_8))
        · rcases e32 G with r3_8|b3_8
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 509107917825 0 4 5 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 19485111585 0 1 3 8 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e16 G with r1_8|b1_8
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 113262591562785 0 1 8 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 73693057865505 0 1 10 11 3 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 363083085345 0 1 3 8 9 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 27188082465 0 1 3 6 7 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 287920588065 0 1 8 9 2 5 4 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_0 G r0_6))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 94570893887265 0 1 8 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 433867798305 0 1 3 6 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 11356487518480 1 7 6 8 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_1 G b1_10))
                                  · exact Or.inr (fast10 9239285508385 0 1 7 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 94570893887265 0 1 8 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 32366548065 0 4 5 2 3 1 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 169906277720320 2 3 6 4 5 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e31 G with r3_7|b3_7
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 15189046305 0 1 8 2 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 26936424225 0 1 3 7 6 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 11356490724880 1 7 6 8 9 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_1 G b1_10))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e8 G with r0_10|b0_10
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 150654571148865 0 4 5 1 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 11584938403600 1 5 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 88613769668385 0 1 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 3987713919265 0 1 10 5 4 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 134729708142625 0 1 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 169670539965985 0 1 4 5 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 9239291053345 0 1 7 3 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 7177701206305 0 1 7 4 5 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · rcases e26 G with r2_10|b2_10
                  · rcases e29 G with r3_5|b3_5
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 76446123505185 0 1 3 11 10 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 111703512740865 0 4 5 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 93060794417185 0 1 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e23 G with r2_7|b2_7
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151002463499265 0 4 5 2 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 149096037237520 1 7 2 3 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 57836573128720 1 7 11 10 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e31 G with r3_7|b3_7
                      · rcases e29 G with r3_5|b3_5
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 289466315265 0 2 8 9 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 371669103105 0 2 5 4 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 653680527105 0 6 7 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 149096082200080 1 7 6 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                · exact Or.inr (fast10 93060794417185 0 1 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 76374059057185 0 1 7 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 149096035997200 1 7 4 5 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e12 G with r1_4|b1_4
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150658867229985 0 1 4 5 2 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 149096618939920 1 4 6 7 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 9085209110305 0 1 8 9 7 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 9239285508385 0 1 7 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
          · rcases e26 G with r2_10|b2_10
            · rcases e23 G with r2_7|b2_7
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 75868607100705 0 1 3 11 10 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 76446123505185 0 1 3 11 10 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 75906936748065 0 1 3 11 10 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_8 (r8_0 G r0_8))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 75868608149025 0 1 3 11 10 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 76456591898145 0 1 3 11 10 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 70958882764065 0 1 3 11 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 70371049420065 0 1 3 11 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e25 G with r2_9|b2_9
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 70813424301345 0 1 3 11 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e3 G with r0_5|b0_5
                                            · rcases e44 G with r5_8|b5_8
                                              · exact Or.inl (fast9 70811134801185 0 1 3 11 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e38 G with r4_8|b4_8
                                                  · exact Or.inl (fast9 70811135784225 0 1 3 11 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 70370481222945 0 1 3 11 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e7 G with r0_9|b0_9
                                                      · rcases e31 G with r3_7|b3_7
                                                        · exact Or.inl (fast9 150634790810625 0 4 5 2 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                        · rcases e5 G with r0_7|b0_7
                                                          · rcases e48 G with r6_8|b6_8
                                                            · exact Or.inl (fast9 71023307273505 0 1 3 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                            · rcases e33 G with r3_9|b3_9
                                                              · exact Or.inl (fast9 151066888008705 0 4 5 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                              · rcases e30 G with r3_6|b3_6
                                                                · exact Or.inl (fast9 150634539152385 0 4 5 2 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                                · rcases e19 G with r1_11|b1_11
                                                                  · rcases e12 G with r1_4|b1_4
                                                                    · exact Or.inl (fast9 87963482679105 0 5 4 1 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 92804197023760 1 4 5 10 11 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_1 G b1_7))
                                                                  · exact Or.inr (fast10 186251852857360 1 7 6 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                                                          · rcases e19 G with r1_11|b1_11
                                                            · rcases e16 G with r1_8|b1_8
                                                              · exact Or.inl (fast9 106205954593905 0 4 5 2 3 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                                                              · exact Or.inr (fast10 132369437949985 0 1 8 4 5 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                            · exact Or.inr (fast10 61871846981665 0 1 11 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 167843905994785 0 1 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 169905490296865 0 1 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 113611425513505 0 1 7 8 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 93060794425600 2 3 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
                                    · exact Or.inr (fast10 130032439271680 2 3 8 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                                · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                            · exact Or.inr (fast10 150922909262080 2 3 8 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6))
                        · exact Or.inr (fast10 9159713370640 1 2 3 8 9 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 8285870989345 0 1 7 6 4 5 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
              · exact Or.inr (fast10 92787021717760 2 3 8 10 11 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 169614824055040 2 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
      · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_382 (_r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (r2_8 : G.red 2 8) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (r2_5 : G.red 2 5) (r0_6 : G.red 0 6) (b9_10 : G.blue 9 10) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r2_10 : G.red 2 10) (r0_8 : G.red 0 8) (b4_9 : G.blue 4 9) (b9_11 : G.blue 9 11) (b5_8 : G.blue 5 8) (r0_9 : G.red 0 9) (b5_6 : G.blue 5 6) (_r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e10 G with r1_2|b1_2
  · rcases e37 G with r4_7|b4_7
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 590143095585 0 1 2 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 654567605025 0 1 2 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 653679396705 0 6 7 4 5 1 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5) r1_2 r2_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e28 G with r3_4|b3_4
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 654278145825 0 1 3 4 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 111328389986320 1 5 4 9 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 95140658233360 1 5 4 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
    · rcases e22 G with r2_6|b2_6
      · rcases e43 G with r5_7|b5_7
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 654251066145 0 1 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 167127183459105 0 1 2 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e25 G with r2_9|b2_9
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 92361282945825 0 1 2 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 654451160865 0 1 3 4 5 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 289751500065 0 1 8 9 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 132603412045840 1 7 6 5 4 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 62299665015040 2 3 11 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
        · rcases e54 G with r7_10|b7_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 130396616393505 0 1 2 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 129743790342945 0 1 2 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 113252000662305 0 1 2 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e8 G with r0_10|b0_10
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 167488524387105 0 1 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57176056465185 0 1 11 10 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 6598488045345 0 1 3 6 7 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e3 G with r0_5|b0_5
                            · rcases e25 G with r2_9|b2_9
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 167424099877665 0 1 2 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 167415510074625 0 4 8 9 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 167127751525665 0 1 4 5 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 130105987989520 1 4 5 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_1 G b1_7))
                              · exact Or.inr (fast10 176364838274320 1 7 6 3 2 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_1 G b1_11))
                            · exact Or.inr (fast10 106133820362785 0 1 7 6 3 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 176575290426640 1 7 6 3 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_1 G b1_11))
                  · exact Or.inr (fast10 169905490296865 0 1 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e20 G with r2_4|b2_4
            · rcases e53 G with r7_9|b7_9
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 92949366965025 0 1 2 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 92868081353505 0 1 2 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 509109142305 0 1 2 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 167488272728865 0 1 2 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 362397841185 0 1 3 8 9 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 590394623265 0 1 4 5 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 132240586727440 1 4 5 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 167827832316160 2 3 8 4 5 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                    · exact Or.inr (fast10 95138704064545 0 1 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · rcases e57 G with r8_11|b8_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 130395212612385 0 1 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 130395211629345 0 1 2 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 130396364735265 0 1 2 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 151076548392225 0 1 3 7 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_2 G r2_7) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 151076632265505 0 1 2 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 94781348251425 0 1 9 8 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 151075474912545 0 1 3 4 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_2 G r2_4) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 132667836555280 1 7 6 5 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 95138636972065 0 1 7 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 169905490296865 0 1 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 62299665998080 2 3 11 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · rcases e8 G with r0_10|b0_10
                  · rcases e47 G with r5_11|b5_11
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 93011818513185 0 1 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 129743538684705 0 1 2 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 75907225224705 0 4 5 11 10 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 113249854175265 0 1 3 4 5 11 10 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_0 G r0_6))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 150920863548705 0 1 8 9 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 132603412045840 1 7 6 5 4 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 57901905813760 2 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e51 G with r6_11|b6_11
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 150931173802785 0 1 2 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 113250864268065 0 1 2 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 113250855893025 0 1 3 7 6 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_0 G r0_4))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 113250865251105 0 1 2 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 150922583999745 0 4 8 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 73668983523105 0 1 10 11 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 92359087372065 0 1 3 10 11 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                                            · rcases e16 G with r1_8|b1_8
                                              · exact Or.inl (fast9 150922583868705 0 1 8 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169541524291600 1 8 9 4 5 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 150922583868705 0 1 8 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 148724523569185 0 1 8 9 4 5 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_0 G b0_7))
                                      · exact Or.inr (fast10 186398164721920 2 3 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                · exact Or.inr (fast10 95138636972065 0 1 7 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e41 G with r4_11|b4_11
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 129743539667745 0 1 2 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 57829419517185 0 4 11 10 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 92361275619105 0 1 3 10 11 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 57764743349505 0 4 11 10 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 73669584160545 0 1 10 11 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 57829167858945 0 4 11 10 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 105555670939425 0 1 3 5 4 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 169686162898960 1 7 6 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_1 G b1_10))
                                          · exact Or.inr (fast10 144399643574305 0 1 10 8 9 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 179874647384320 2 3 10 6 7 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 167423848219425 0 1 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 434925733665 0 1 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 5052864529665 0 4 5 10 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_2 G r2_10) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 27189065505 0 1 3 6 7 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                                        · rcases e27 G with r2_11|b2_11
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 74322093933825 0 4 10 11 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 224791103265 0 1 9 8 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 95284445528080 1 7 6 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                                          · exact Or.inr (fast10 186334527627520 2 3 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                    · exact Or.inr (fast10 167635313754145 0 1 6 4 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 509360800545 0 1 2 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 167422127899425 0 1 2 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 167415258416385 0 4 8 9 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 225895057185 0 1 9 8 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 28324476705 0 1 3 5 4 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 (r8_2 G r2_8) r2_6 (r6_7 G) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 132667837538320 1 7 6 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 652908901665 0 1 3 6 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 186398952136960 2 3 6 4 5 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 74321842275585 0 4 10 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 74257417766145 0 4 10 11 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 6599624439585 0 1 3 5 4 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 57177161402145 0 1 11 10 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_0 G r0_7))
                                              · rcases e13 G with r1_5|b1_5
                                                · exact Or.inl (fast9 111053227951905 0 1 5 4 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                · rcases e30 G with r3_6|b3_6
                                                  · exact Or.inl (fast9 167125841294625 0 1 3 6 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 130105987006480 1 5 4 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_1 G b1_7))
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 5052612871425 0 4 5 10 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_2 G r2_10) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 4988188361985 0 4 5 10 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_2 G r2_10) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 6599625422625 0 1 3 4 5 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                                              · rcases e19 G with r1_11|b1_11
                                                · exact Or.inl (fast9 57177160419105 0 1 11 10 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 111053228934945 0 1 4 5 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e30 G with r3_6|b3_6
                                                    · exact Or.inl (fast9 167125842277665 0 1 3 6 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 130105987989520 1 4 5 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_1 G b1_7))
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 6598237370145 0 1 3 7 6 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 57176309106465 0 1 11 10 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                                              · rcases e16 G with r1_8|b1_8
                                                · exact Or.inl (fast9 167415258285345 0 1 8 9 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e33 G with r3_9|b3_9
                                                  · exact Or.inl (fast9 167402373395745 0 1 3 9 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 130404389781520 1 7 6 4 5 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_1 G b1_8))
                                          · rcases e48 G with r6_8|b6_8
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 225042761505 0 1 9 8 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                                              · rcases e31 G with r3_7|b3_7
                                                · exact Or.inl (fast9 26937407265 0 1 3 7 6 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                                                · rcases e28 G with r3_4|b3_4
                                                  · exact Or.inl (fast9 654563357985 0 1 3 4 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                  · exact Or.inr (fast10 132667836555280 1 7 6 5 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e16 G with r1_8|b1_8
                                                · exact Or.inl (fast9 289467270945 0 1 8 9 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                                                · rcases e31 G with r3_7|b3_7
                                                  · exact Or.inl (fast9 413484463905 0 1 3 7 6 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                                                  · rcases e28 G with r3_4|b3_4
                                                    · exact Or.inl (fast9 590138848545 0 1 3 4 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 132603412045840 1 7 6 5 4 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                              · rcases e12 G with r1_4|b1_4
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 436344129345 0 5 4 1 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e29 G with r3_5|b3_5
                                                    · rcases e30 G with r3_6|b3_6
                                                      · exact Or.inl (fast9 652940105505 0 1 4 5 3 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                      · exact Or.inr (fast10 95220021018640 1 7 6 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                                                    · exact Or.inr (fast10 132603413028880 1 7 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                                · rcases e32 G with r3_8|b3_8
                                                  · rcases e29 G with r3_5|b3_5
                                                    · exact Or.inl (fast9 436345128705 0 4 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                    · exact Or.inr (fast10 95140659216400 1 4 5 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                                                  · exact Or.inr (fast10 132240586727440 1 4 5 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 654531839745 0 5 4 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 186398984577280 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                      · exact Or.inr (fast10 186398952136960 2 3 6 4 5 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 167495137887345 0 4 5 2 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 148862111383585 0 1 8 5 4 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 144399643574305 0 1 10 8 9 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 167569032282145 0 1 7 6 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                      · exact Or.inr (fast10 62300484870400 2 3 11 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 169905490296865 0 1 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 59672004010240 2 3 11 9 8 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
      · exact Or.inr (fast10 57610987905280 2 3 11 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
  · exact Or.inr (fast10 70740954591760 1 2 3 11 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_383 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (r2_8 : G.red 2 8) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e34 G with r3_10|b3_10
    · rcases e4 G with r0_6|b0_6
      · rcases e28 G with r3_4|b3_4
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 290069041665 0 2 8 9 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 167422959056385 0 6 7 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 130030143885825 0 2 8 9 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · rcases e7 G with r0_9|b0_9
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167413537985025 0 2 8 9 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 57204678415905 0 1 11 10 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 57206967916065 0 1 11 10 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 57827440088865 0 1 11 10 3 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e30 G with r3_6|b3_6
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 167415509963265 0 2 8 9 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 53431087679265 0 1 11 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 57176909893665 0 1 11 10 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 57543972456225 0 1 11 10 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                                          · rcases e32 G with r3_8|b3_8
                                            · rcases e10 G with r1_2|b1_2
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 167142954062625 0 1 2 8 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e31 G with r3_7|b3_7
                                                  · rcases e50 G with r6_10|b6_10
                                                    · exact Or.inl (fast9 167144675365665 0 1 2 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                    · rcases e39 G with r4_9|b4_9
                                                      · exact Or.inl (fast9 363076154145 0 1 2 8 9 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                      · rcases e8 G with r0_10|b0_10
                                                        · rcases e49 G with r6_9|b6_9
                                                          · exact Or.inl (fast9 360886924065 0 1 2 8 9 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                          · rcases e6 G with r0_8|b0_8
                                                            · rcases e3 G with r0_5|b0_5
                                                              · rcases e38 G with r4_8|b4_8
                                                                · exact Or.inl (fast9 19484996385 0 1 2 8 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                                · rcases e41 G with r4_11|b4_11
                                                                  · exact Or.inl (fast9 150650279645985 0 1 2 8 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                                  · rcases e59 G with r9_11|b9_11
                                                                    · exact Or.inl (fast9 105913903510305 0 1 2 8 9 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                                    · rcases e5 G with r0_7|b0_7
                                                                      · rcases e42 G with r5_6|b5_6
                                                                        · exact Or.inl (fast9 19737760545 0 1 2 8 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                                        · rcases e17 G with r1_9|b1_9
                                                                          · exact Or.inl (fast9 151066884846705 0 4 3 2 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                                          · rcases e27 G with r2_11|b2_11
                                                                            · exact Or.inl (fast9 53210359821345 0 1 11 2 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                                            · exact Or.inr (fast10 132667837515280 1 7 6 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                                                      · rcases e13 G with r1_5|b1_5
                                                                        · exact Or.inl (fast9 88613768554305 0 4 5 1 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                        · exact Or.inr (fast10 167570920701985 0 1 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 167569032282145 0 1 7 6 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 132603632223265 0 1 7 2 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                        · exact Or.inr (fast10 169768053440545 0 1 7 6 4 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
                                                  · rcases e51 G with r6_11|b6_11
                                                    · exact Or.inl (fast9 148794998022945 0 1 2 8 9 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                                              · rcases e5 G with r0_7|b0_7
                                                · rcases e14 G with r1_6|b1_6
                                                  · exact Or.inl (fast9 111053227835505 0 4 5 3 10 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_1 G r1_11) r1_6 (r6_7 G) (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 148870449529360 1 2 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                                                · exact Or.inr (fast10 167635263423265 0 1 2 4 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 130032439271680 2 3 8 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                                      · exact Or.inr (fast10 130041027109120 2 3 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                                  · exact Or.inr (fast10 57683715170560 2 3 11 10 5 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                              · exact Or.inr (fast10 148804571111680 2 3 6 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                            · exact Or.inr (fast10 111068667488545 0 1 7 8 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e10 G with r1_2|b1_2
                        · rcases e30 G with r3_6|b3_6
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 8059657151265 0 1 2 8 9 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167144390161185 0 1 2 8 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 363076215585 0 1 2 8 9 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 113610475537185 0 1 2 8 9 11 10 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_0 G r0_4))
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 360887907105 0 1 2 8 9 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e35 G with r3_11|b3_11
                                            · rcases e58 G with r9_10|b9_10
                                              · exact Or.inl (fast9 6957857010465 0 1 2 8 9 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
                                              · rcases e32 G with r3_8|b3_8
                                                · rcases e42 G with r5_6|b5_6
                                                  · exact Or.inl (fast9 19737760545 0 1 2 8 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 113266887512865 0 1 2 8 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                    · rcases e8 G with r0_10|b0_10
                                                      · rcases e41 G with r4_11|b4_11
                                                        · exact Or.inl (fast9 129759561929505 0 1 2 8 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                        · rcases e31 G with r3_7|b3_7
                                                          · rcases e50 G with r6_10|b6_10
                                                            · exact Or.inl (fast9 167144675365665 0 1 2 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                            · rcases e51 G with r6_11|b6_11
                                                              · exact Or.inl (fast9 150652000949025 0 1 2 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                              · rcases e39 G with r4_9|b4_9
                                                                · exact Or.inl (fast9 363327812385 0 1 2 8 9 4 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                                · rcases e22 G with r2_6|b2_6
                                                                  · exact Or.inl (fast9 654280181505 0 5 4 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · exact Or.inr (fast10 186333454009360 1 7 6 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                                          · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                                                      · exact Or.inr (fast10 134729708142625 0 1 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                                · exact Or.inr (fast10 186397826966800 1 7 4 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                                            · exact Or.inr (fast10 59672004993280 2 3 11 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                          · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 59672823857185 0 1 11 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 57610420682785 0 1 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 186333454681360 1 7 6 3 2 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 186334559076880 1 2 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 130039538559265 0 1 7 9 8 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 113903952666880 2 3 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
      · exact Or.inr (fast10 76374090514465 0 1 7 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
    · rcases e59 G with r9_11|b9_11
      · rcases e4 G with r0_6|b0_6
        · rcases e38 G with r4_8|b4_8
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 167147250005025 0 1 3 2 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e10 G with r1_2|b1_2
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 23781061665 0 1 3 2 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 113595593540385 0 1 2 3 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 132375338038305 0 1 3 2 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 158900908488225 0 1 5 4 8 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 369527046945 0 1 2 3 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 167495135085345 0 1 2 3 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 158699050451745 0 1 2 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 74182675752225 0 1 10 11 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · rcases e7 G with r0_9|b0_9
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 371666141985 0 1 2 3 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 88403321828385 0 1 3 2 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 88540902208545 0 1 3 2 11 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 8066831517985 0 1 7 6 9 8 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                                            · exact Or.inr (fast10 113250580924705 0 1 7 6 4 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                                      · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 9939433391905 0 1 7 6 4 5 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
                        · exact Or.inr (fast10 10411879800865 0 1 7 6 4 5 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_0 G b0_3))
                    · exact Or.inr (fast10 179583729475840 2 3 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11))
              · exact Or.inr (fast10 4834681434640 1 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
          · exact Or.inr (fast10 74321567883520 2 3 10 11 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
        · exact Or.inr (fast10 75867284399905 0 1 7 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
      · exact Or.inr (fast10 109214452752640 2 3 10 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
  · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))

theorem b910_384 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (b2_8 : G.blue 2 8) (r3_10 : G.red 3 10) (r1_7 : G.red 1 7) (r3_9 : G.red 3 9) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · exact Or.inl (fast9 92360965435425 0 1 3 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
  · rcases e12 G with r1_4|b1_4
    · exact Or.inl (fast9 92360957047425 0 2 3 10 11 6 7 1 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_4 (r4_0 G r0_4))
    · rcases e1 G with r0_3|b0_3
      · rcases e9 G with r0_11|b0_11
        · rcases e4 G with r0_6|b0_6
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 363079032945 0 4 5 8 9 3 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 148795803328545 0 1 7 8 9 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e7 G with r0_9|b0_9
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 88468608813345 0 1 7 6 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 158628040421985 0 2 3 9 8 1 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 94558881411105 0 1 7 6 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 95177347729185 0 1 7 6 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 150772260025425 0 9 3 2 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 150678026924560 1 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                    · exact Or.inr (fast10 169841602527265 0 1 4 6 7 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e26 G with r2_10|b2_10
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 113250864275505 0 3 1 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_1 G r1_3) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 113976965005345 0 1 4 6 7 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 113976893704225 0 1 4 5 7 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 148806025019425 0 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 186334276943905 0 1 4 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 113285404010785 0 1 4 5 7 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))

theorem b910_385 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (b2_8 : G.blue 2 8) (r3_10 : G.red 3 10) (r1_7 : G.red 1 7) (r3_9 : G.red 3 9) (_b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e50 G with r6_10|b6_10
    · exact Or.inl (fast9 4399750001265 0 2 3 10 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
    · rcases e9 G with r0_11|b0_11
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 167127180013665 0 4 5 6 7 1 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) (r7_1 G r1_7) r1_3 r3_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 167560431562785 0 1 7 6 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 167559562555425 0 1 5 4 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e18 G with r1_10|b1_10
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 167422126469745 0 2 3 9 8 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e17 G with r1_9|b1_9
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 413483479665 0 2 3 7 6 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 434874430065 0 2 3 7 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 158845075993185 0 2 3 4 5 1 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 167127112902465 0 4 5 1 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 167495137914945 0 4 5 1 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 169752262877440 2 3 8 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                      · exact Or.inr (fast10 151021624172800 2 3 4 5 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 167126611947585 0 6 7 1 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 167127112902465 0 4 5 1 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 169696427188480 2 3 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (fast10 148668586197025 0 1 9 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e6 G with r0_8|b0_8
                · rcases e1 G with r0_3|b0_3
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 276581397105 0 2 3 9 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 589756003905 0 4 5 1 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 589856665665 0 4 5 1 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 167570889253120 2 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                  · exact Or.inr (fast10 3814004730145 0 1 10 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e17 G with r1_9|b1_9
        · rcases e42 G with r5_6|b5_6
          · exact Or.inl (fast9 276614951505 0 2 3 9 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_1 G r1_9) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
          · rcases e16 G with r1_8|b1_8
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 413483479665 0 2 3 7 6 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e12 G with r1_4|b1_4
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 26936423025 0 2 3 7 6 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 92384755528305 0 2 3 10 11 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 130030143885345 0 1 8 9 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 94847910899745 0 1 8 9 11 10 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 298776539745 0 2 3 9 8 1 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e19 G with r1_11|b1_11
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 507616987425 0 1 7 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 298618270305 0 2 3 9 8 1 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 167570889244705 0 1 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 176285194584865 0 1 2 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e1 G with r0_3|b0_3
                            · rcases e30 G with r3_6|b3_6
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 92771302584945 0 2 3 10 11 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 413735137905 0 2 3 6 7 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 443263045665 0 1 7 6 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 27188081265 0 2 3 6 7 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e14 G with r1_6|b1_6
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 289751519265 0 1 8 9 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                · rcases e29 G with r3_5|b3_5
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 111051807485985 0 1 6 7 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e46 G with r5_10|b5_10
                                                      · exact Or.inl (fast9 113250830733345 0 1 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                      · rcases e6 G with r0_8|b0_8
                                                        · exact Or.inl (fast9 590108323905 0 4 5 1 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                                        · rcases e19 G with r1_11|b1_11
                                                          · rcases e32 G with r3_8|b3_8
                                                            · rcases e58 G with r9_10|b9_10
                                                              · exact Or.inl (fast9 111338446221345 0 1 8 9 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                              · rcases e7 G with r0_9|b0_9
                                                                · exact Or.inl (fast9 654532833345 0 4 5 1 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                                · rcases e21 G with r2_5|b2_5
                                                                  · rcases e22 G with r2_6|b2_6
                                                                    · exact Or.inl (fast9 14336739105 0 1 8 3 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                                    · exact Or.inr (fast10 185969492296705 0 9 8 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 185970059510785 0 9 8 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                            · rcases e20 G with r2_4|b2_4
                                                              · rcases e26 G with r2_10|b2_10
                                                                · exact Or.inl (fast9 113250822346785 0 1 6 7 3 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_0 G r0_4))
                                                                · exact Or.inr (fast10 169889415635200 2 3 8 5 4 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_2 G b2_10))
                                                              · exact Or.inr (fast10 185828326585345 0 8 3 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 57838300168225 0 1 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 151158776930560 2 3 5 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                                              · exact Or.inr (fast10 186334526636065 0 1 6 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 179810222866465 0 1 10 6 7 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 57838267736320 2 3 11 10 6 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_2 G b2_8))
                                    · exact Or.inr (fast10 151158777913600 2 3 4 5 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                              · exact Or.inr (fast10 93022071496960 2 3 6 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                            · exact Or.inr (fast10 176285194593025 0 3 2 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176285194584865 0 1 2 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 183990363553825 0 1 4 5 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
            · rcases e37 G with r4_7|b4_7
              · rcases e29 G with r3_5|b3_5
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 371635863585 0 1 5 3 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 94781347295265 0 1 9 8 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 298506991905 0 1 3 9 8 5 4 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 482482620705 0 1 5 4 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 148435684899105 0 1 3 5 4 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 130293473513505 0 1 5 4 7 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 129743723246625 0 1 3 2 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 113251849681185 0 1 3 5 4 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 508151761185 0 1 5 4 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e28 G with r3_4|b3_4
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 5499826497825 0 1 5 4 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 186243832348705 0 1 8 7 6 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 175937303237665 0 1 8 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176209746364705 0 1 8 9 5 4 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 140752357533985 0 1 8 5 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 186107498463265 0 1 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e40 G with r4_10|b4_10
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 150634438616865 0 1 5 4 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 176211893815585 0 1 8 9 5 4 6 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 185831800701985 0 1 8 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 175937302254625 0 1 8 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186107246805025 0 1 8 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e21 G with r2_5|b2_5
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 361591564065 0 1 7 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
            · exact Or.inr (fast10 186059967496225 0 1 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 176147755631905 0 1 9 8 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
  · rcases e50 G with r6_10|b6_10
    · exact Or.inl (fast9 4399750001265 0 2 3 10 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
    · exact Or.inr (fast10 76528642105600 2 3 7 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))

theorem b910_386 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (b2_8 : G.blue 2 8) (r3_10 : G.red 3 10) (r1_7 : G.red 1 7) (r3_9 : G.red 3 9) (b6_11 : G.blue 6 11) (b1_5 : G.blue 1 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e30 G with r3_6|b3_6
    · rcases e7 G with r0_9|b0_9
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 443263045665 0 1 7 6 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
        · rcases e26 G with r2_10|b2_10
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 167487350007585 0 1 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 9230757165345 0 1 7 6 8 9 3 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 167126844467025 0 4 5 7 1 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e18 G with r1_10|b1_10
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 4399783555665 0 2 3 10 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_1 G r1_10) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 167538956719905 0 1 7 6 3 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 167127465214065 0 4 5 3 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 581518534945 0 1 5 4 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e29 G with r3_5|b3_5
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130396079542305 0 1 7 6 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 167126360278785 0 7 6 3 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 74258465554465 0 1 10 11 6 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 167538956719905 0 1 7 6 3 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 169696425083920 1 5 4 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 167538956719905 0 1 7 6 3 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 169696424899600 1 5 3 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 113284144736545 0 1 5 4 6 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
          · rcases e17 G with r1_9|b1_9
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 167341958656065 0 8 9 1 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 131986042915105 0 1 5 4 6 7 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 113976958715920 1 5 4 6 7 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · rcases e20 G with r2_4|b2_4
      · rcases e18 G with r1_10|b1_10
        · rcases e7 G with r0_9|b0_9
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 3951377663265 0 1 10 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 619353376545 0 1 7 6 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 434664732705 0 1 7 6 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                · rcases e40 G with r4_10|b4_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 130395207447585 0 1 3 2 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 167126577280545 0 1 7 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e25 G with r2_9|b2_9
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 9157676201505 0 1 7 8 9 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 9140563441185 0 1 7 6 9 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 150907978659105 0 1 3 9 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 6086841100065 0 1 7 6 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 167340516074865 0 8 9 4 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 93022070513920 2 3 6 10 11 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 167400652092705 0 1 3 9 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 150678025557025 0 1 5 2 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 88005611391265 0 1 5 4 11 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 169359237736225 0 1 5 4 6 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 132668911264000 2 3 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 123181359999265 0 1 5 4 6 7 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 95220557881600 2 3 6 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
          · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 169550396024080 1 5 9 8 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 95138954748160 2 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
  · rcases e30 G with r3_6|b3_6
    · rcases e53 G with r7_9|b7_9
      · rcases e23 G with r2_7|b2_7
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 443732800545 0 1 3 2 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
          · rcases e18 G with r1_10|b1_10
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 92867930372385 0 1 3 10 11 8 9 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 3815542179105 0 1 10 3 2 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                · rcases e54 G with r7_10|b7_10
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 129743723246625 0 1 3 2 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 3300271932705 0 1 10 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 148847729390625 0 1 3 2 7 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 8110249423905 0 1 3 2 7 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e31 G with r3_7|b3_7
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 4769678637345 0 1 3 10 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 3574763976225 0 1 10 9 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 8248032310305 0 1 3 2 6 7 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 5787585898785 0 1 8 9 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 175937302254625 0 1 8 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 93022133428480 2 3 5 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8))
                              · exact Or.inr (fast10 175962213087265 0 1 5 4 6 7 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_11 (b11_0 G b0_11))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e29 G with r3_5|b3_5
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 3299701519905 0 1 10 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 186397372974625 0 1 5 4 6 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 132604518211840 2 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 175962213087265 0 1 5 4 6 7 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 186116086300705 0 1 5 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 179583729467425 0 1 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 185853522741025 0 1 5 4 6 7 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 185851912152865 0 1 5 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_387 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (b2_8 : G.blue 2 8) (r3_10 : G.red 3 10) (b1_7 : G.blue 1 7) (_r0_3 : G.red 0 3) (r0_11 : G.red 0 11) (r3_9 : G.red 3 9) (r0_6 : G.red 0 6) (b5_8 : G.blue 5 8) (r1_2 : G.red 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e43 G with r5_7|b5_7
    · exact Or.inl (fast9 371255231265 0 1 2 3 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
    · rcases e42 G with r5_6|b5_6
      · exact Or.inl (fast9 298089787425 0 1 3 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 92803656855585 0 1 3 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 167487383560305 0 6 7 8 9 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e29 G with r3_5|b3_5
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 444684521985 0 2 4 5 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 169905202988560 1 7 6 5 4 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
            · exact Or.inr (fast10 169905202681360 1 7 6 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
  · rcases e43 G with r5_7|b5_7
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 298658967585 0 1 3 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 298341445665 0 1 3 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 92361282957345 0 1 3 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e30 G with r3_6|b3_6
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 167126928351345 0 4 5 7 6 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 57176593355265 0 2 11 10 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 169767765018640 1 7 6 4 5 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_1 G b1_10))
            · rcases e18 G with r1_10|b1_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 3300841112865 0 1 10 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 95138954748160 2 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
              · exact Or.inr (fast10 169351155565840 1 7 6 3 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e19 G with r1_11|b1_11
      · rcases e37 G with r4_7|b4_7
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 5499863384865 0 1 2 3 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 92361281974305 0 1 3 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e30 G with r3_6|b3_6
              · rcases e7 G with r0_9|b0_9
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 654530003745 0 1 2 3 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150633965573745 0 4 7 6 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 169832477949985 0 1 7 6 4 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 57176903603745 0 1 11 10 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 95138954748160 2 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
        · rcases e42 G with r5_6|b5_6
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 5499295187745 0 1 2 3 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 345334432545 0 1 2 3 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 369527046945 0 1 2 3 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                · rcases e27 G with r2_11|b2_11
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 369493623585 0 1 2 3 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 75866428760865 0 1 2 11 10 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 111050834264865 0 1 2 3 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 151020770894080 2 3 6 7 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 57176341696545 0 1 11 10 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e7 G with r0_9|b0_9
            · rcases e38 G with r4_8|b4_8
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 6150399935265 0 1 2 3 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 158699050451745 0 1 2 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150920855967345 0 4 8 9 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 92874373411425 0 2 3 10 11 1 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                      · exact Or.inr (fast10 169550399537185 0 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 92978290919265 0 6 7 10 11 1 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11) r1_2 (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e25 G with r2_9|b2_9
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 92977455335265 0 4 5 10 11 1 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11) r1_2 (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 130017258984225 0 1 2 9 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 167402373403425 0 1 2 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 111639923802225 0 6 7 3 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 111639923803905 0 6 7 3 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 130468814260240 1 7 6 4 5 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 169832477949985 0 1 7 6 4 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 113838108324945 0 4 3 2 1 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 130405214920960 2 3 4 6 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_2 G b2_8))
                            · exact Or.inr (fast10 132603699339520 2 3 7 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 94832886903585 0 1 2 9 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 r9_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e58 G with r9_10|b9_10
                            · rcases e14 G with r1_6|b1_6
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 76349637157665 0 1 2 11 10 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 76381849412385 0 1 2 11 10 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 111327850805025 0 1 3 9 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 111327850820385 0 1 2 9 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 r9_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 111325561303665 0 2 3 9 10 11 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e59 G with r9_11|b9_11
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 130085978456865 0 1 2 3 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 111328102462065 0 2 3 9 10 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_1 G r1_11) r1_6 (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e18 G with r1_10|b1_10
                                                    · rcases e39 G with r4_9|b4_9
                                                      · rcases e21 G with r2_5|b2_5
                                                        · exact Or.inl (fast9 167538088833825 0 1 2 5 4 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e3 G with r0_5|b0_5
                                                          · exact Or.inl (fast9 111531720721185 0 1 2 3 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                          · rcases e17 G with r1_9|b1_9
                                                            · rcases e32 G with r3_8|b3_8
                                                              · exact Or.inl (fast9 76446123516705 0 1 2 11 10 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                              · rcases e26 G with r2_10|b2_10
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · exact Or.inl (fast9 76416109082145 0 1 6 11 10 2 3 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                                                  · exact Or.inr (fast10 150677773898785 0 1 5 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 129787623392545 0 1 5 3 2 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 251092371745 0 1 9 5 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 663156704545 0 1 5 3 2 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 3343468824865 0 1 10 5 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                                                · exact Or.inr (fast10 169352828568865 0 1 5 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 149097108489505 0 1 5 3 2 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 113293461640225 0 1 7 2 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 94602081110305 0 1 6 7 11 10 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 132604518211840 2 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 150676853516065 0 1 7 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e30 G with r3_6|b3_6
                      · rcases e29 G with r3_5|b3_5
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 123798140634465 0 4 5 3 2 1 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 57829167747105 0 1 11 10 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 92359131039585 0 4 5 10 11 1 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11) r1_2 (r2_3 G) r3_6 (r6_0 G r0_6))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 57683709284385 0 1 11 10 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 151002463486065 0 4 5 3 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e3 G with r0_5|b0_5
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 57176909770785 0 1 11 10 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 57176309133345 0 1 11 10 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                · rcases e6 G with r0_8|b0_8
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 57543981821985 0 1 11 10 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                    · rcases e39 G with r4_9|b4_9
                                                      · exact Or.inl (fast9 57763021934625 0 1 11 10 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                      · rcases e5 G with r0_7|b0_7
                                                        · rcases e49 G with r6_9|b6_9
                                                          · exact Or.inl (fast9 57764743237665 0 1 11 10 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e27 G with r2_11|b2_11
                                                            · rcases e20 G with r2_4|b2_4
                                                              · exact Or.inl (fast9 52779114918945 0 1 11 2 4 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                              · rcases e13 G with r1_5|b1_5
                                                                · exact Or.inl (fast9 87963483665985 0 4 5 1 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                                · exact Or.inr (fast10 132313600164880 1 5 4 2 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                                            · exact Or.inr (fast10 130404389750800 1 7 6 4 5 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_8 G) (b8_1 G b1_8))
                                                        · exact Or.inr (fast10 167416338645025 0 1 8 9 4 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 76528642097185 0 1 7 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 92771302601505 0 1 2 10 11 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 151140782374945 0 1 7 6 4 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 76382514775585 0 1 7 11 10 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 169841065787425 0 1 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 149161618120960 2 3 4 5 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 93060794425600 2 3 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 131941549622625 0 4 5 3 2 1 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                              · exact Or.inr (fast10 149160830705920 2 3 7 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                      · exact Or.inr (fast10 132668911264000 2 3 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 57901905813760 2 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
            · rcases e13 G with r1_5|b1_5
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 148434224047425 0 4 5 1 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                · exact Or.inr (fast10 132668156280865 0 1 7 4 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e26 G with r2_10|b2_10
        · rcases e29 G with r3_5|b3_5
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 4400351761185 0 1 2 10 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e7 G with r0_9|b0_9
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 5050888311585 0 1 2 10 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 74101079765505 0 2 10 11 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 5785329956385 0 1 8 9 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 5942489924385 0 1 2 3 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 132559876277025 0 1 2 3 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 130085978456865 0 1 2 3 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 167608498275105 0 1 2 3 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 92361534235425 0 1 2 10 11 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 167607961412385 0 1 2 7 6 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e39 G with r4_9|b4_9
                                              · exact Or.inl (fast9 167606809412385 0 1 2 3 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e32 G with r3_8|b3_8
                                                · exact Or.inl (fast9 4767422706465 0 1 2 10 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                · rcases e22 G with r2_6|b2_6
                                                  · exact Or.inl (fast9 113838175310625 0 1 2 6 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 176429263770640 1 7 6 2 3 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_1 G b1_11))
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 4400603296545 0 1 2 10 4 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 130404678172705 0 1 7 6 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 176364834822160 1 7 6 4 5 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_1 G b1_11))
                                  · exact Or.inr (fast10 169841065787425 0 1 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 167606809289505 0 1 2 4 5 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 185852419786000 1 7 6 3 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e6 G with r0_8|b0_8
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 167127213557505 0 4 5 3 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 167126612920065 0 6 7 3 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 186397878518800 1 7 6 2 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 186397825979920 1 7 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 167650632466465 0 1 7 6 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                      · exact Or.inr (fast10 167650632474880 2 3 7 6 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
              · exact Or.inr (fast10 57885012262945 0 1 11 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 185852417566480 1 7 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
        · exact Or.inr (fast10 186260439435280 1 7 6 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_1 G b1_11))

theorem b910_388 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (r0_4 : G.red 0 4) (b2_8 : G.blue 2 8) (r3_10 : G.red 3 10) (b1_7 : G.blue 1 7) (_r0_3 : G.red 0 3) (_r0_11 : G.red 0 11) (r3_9 : G.red 3 9) (r0_6 : G.red 0 6) (_b5_8 : G.blue 5 8) (b1_2 : G.blue 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e18 G with r1_10|b1_10
    · rcases e52 G with r7_8|b7_8
      · exact Or.inl (fast9 57619284775425 0 2 11 10 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
      · rcases e28 G with r3_4|b3_4
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 57176910877185 0 2 11 10 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e3 G with r0_5|b0_5
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 74182675752225 0 1 10 11 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 73669578024225 0 1 10 11 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 73667438929185 0 1 10 11 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e6 G with r0_8|b0_8
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 74255690065185 0 1 10 11 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e30 G with r3_6|b3_6
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 74150613902625 0 1 10 11 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 73669007738145 0 1 10 11 2 7 6 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_0 G r0_4))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 57176057475585 0 2 11 10 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 74079605912865 0 1 10 11 2 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 92947387414065 0 4 1 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_1 G r1_4) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 111276036063760 1 2 9 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
                                      · exact Or.inr (fast10 167570837942800 1 2 3 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                                    · exact Or.inr (fast10 186333740204560 1 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 74079605912865 0 1 10 11 2 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 132668911264000 2 3 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                          · exact Or.inr (fast10 75894916330000 1 2 3 11 10 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                      · rcases e35 G with r3_11|b3_11
                        · rcases e31 G with r3_7|b3_7
                          · rcases e26 G with r2_10|b2_10
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 74101080748065 0 1 10 11 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 95073547072545 0 1 3 2 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 5785330939425 0 1 8 9 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 95039046300705 0 1 3 2 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 148847510706465 0 1 6 7 3 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 57176309133825 0 2 11 10 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 93022071488545 0 1 6 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 158374894650145 0 1 2 3 5 4 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_0 G b0_8))
                                · exact Or.inr (fast10 167650632466465 0 1 7 6 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                            · exact Or.inr (fast10 93022021157665 0 1 2 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 88623974662945 0 1 2 3 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 169344242090785 0 1 2 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 111069878616865 0 1 2 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 167570838925840 1 2 3 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
    · exact Or.inr (fast10 169614824047120 1 2 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
  · exact Or.inr (fast10 57611239555600 1 2 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_389 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (b0_4 : G.blue 0 4) (r1_6 : G.red 1 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · exact Or.inl (fast9 298653542160 1 5 4 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6))
  · rcases e19 G with r1_11|b1_11
    · rcases e58 G with r9_10|b9_10
      · exact Or.inl (fast9 167633412445200 1 6 7 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e30 G with r3_6|b3_6
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 23743195425 0 1 5 4 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 53075175827745 0 1 11 9 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e29 G with r3_5|b3_5
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 167126613054480 1 6 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e34 G with r3_10|b3_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 52778828589345 0 1 11 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 57176875882785 0 1 11 10 3 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 167277534147600 1 9 8 2 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e5 G with r0_7|b0_7
                              · rcases e18 G with r1_10|b1_10
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 75868570413345 0 1 5 11 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 111052942493985 0 1 5 3 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 94783754237985 0 1 9 8 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 3300804356385 0 1 10 5 4 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                          · rcases e15 G with r1_7|b1_7
                                            · rcases e35 G with r3_11|b3_11
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 94560268077345 0 1 5 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                · rcases e49 G with r6_9|b6_9
                                                  · exact Or.inl (fast9 436059785505 0 1 5 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                  · rcases e8 G with r0_10|b0_10
                                                    · exact Or.inl (fast9 150633636512625 0 7 2 3 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e16 G with r1_8|b1_8
                                                      · rcases e25 G with r2_9|b2_9
                                                        · exact Or.inl (fast9 509225490465 0 1 5 4 3 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                                                        · rcases e1 G with r0_3|b0_3
                                                          · rcases e10 G with r1_2|b1_2
                                                            · rcases e48 G with r6_8|b6_8
                                                              · exact Or.inl (fast9 28038158625 0 1 5 4 3 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                              · rcases e12 G with r1_4|b1_4
                                                                · rcases e44 G with r5_8|b5_8
                                                                  · exact Or.inl (fast9 23744178465 0 1 4 5 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                                  · rcases e21 G with r2_5|b2_5
                                                                    · exact Or.inl (fast9 225761974305 0 1 9 8 3 4 5 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 169760850576385 0 4 5 2 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                                · exact Or.inr (fast10 134794952507425 0 1 4 5 6 7 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 169344242090785 0 1 2 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 169344242098945 0 3 2 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 169752262869025 0 1 8 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 62235241488640 2 3 11 7 6 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                            · exact Or.inr (fast10 167569027366945 0 1 7 6 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 151157958058240 2 3 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                                · exact Or.inr (fast10 109214451761185 0 1 10 8 9 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e18 G with r1_10|b1_10
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 75868570413345 0 1 5 11 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 436059785505 0 1 5 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                          · rcases e31 G with r3_7|b3_7
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 111052942493985 0 1 5 3 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 75881452169505 0 1 8 11 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                · rcases e12 G with r1_4|b1_4
                                                  · rcases e35 G with r3_11|b3_11
                                                    · rcases e50 G with r6_10|b6_10
                                                      · exact Or.inl (fast9 94560265128225 0 1 4 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                      · rcases e46 G with r5_10|b5_10
                                                        · exact Or.inl (fast9 5499827480865 0 1 4 5 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                        · rcases e15 G with r1_7|b1_7
                                                          · rcases e21 G with r2_5|b2_5
                                                            · exact Or.inl (fast9 654281176080 1 4 5 2 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_1 G r1_9))
                                                            · exact Or.inr (fast10 148870700073985 0 4 5 2 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 167569027366945 0 1 7 6 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                    · exact Or.inr (fast10 141036679755265 0 4 5 9 8 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 167570921685025 0 1 4 5 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 76311371618305 0 4 5 11 10 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
                                        · exact Or.inr (fast10 130032978952225 0 1 8 9 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 109215272599585 0 1 10 8 9 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 167489235788545 0 3 2 8 9 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 167489235780385 0 1 2 8 9 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                        · exact Or.inr (fast10 111276036063265 0 1 9 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 436093339425 0 1 5 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 436093470480 1 4 5 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_1 G r1_6))
                          · exact Or.inr (fast10 148806025019425 0 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 6004541047585 0 1 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e4 G with r0_6|b0_6
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 225642047265 0 1 9 8 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 129950829663265 0 1 9 2 3 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 148711534650625 0 4 5 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 74394580230400 2 3 10 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
              · rcases e26 G with r2_10|b2_10
                · rcases e25 G with r2_9|b2_9
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 167560146339600 1 7 6 3 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 57214987437345 0 1 11 10 2 7 6 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 134730527023360 2 3 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
        · rcases e20 G with r2_4|b2_4
          · rcases e1 G with r0_3|b0_3
            · rcases e24 G with r2_8|b2_8
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 517010134305 0 1 5 4 2 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                · rcases e59 G with r9_11|b9_11
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 92801361549345 0 1 5 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 92801408735265 0 1 6 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 106068515788065 0 1 5 4 2 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 53072919762465 0 1 11 9 8 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                          · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 289467279120 1 3 8 9 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_1 G r1_5))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 35491583265 0 1 6 7 2 4 5 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_0 G r0_3))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 111703511757840 1 5 4 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 113491635208225 0 1 9 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e5 G with r0_7|b0_7
                              · rcases e25 G with r2_9|b2_9
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 129762102097185 0 1 3 8 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 129776735261985 0 1 5 4 2 10 11 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_0 G r0_3))
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 8059908797985 0 1 3 8 9 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 19737752865 0 1 3 8 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e15 G with r1_7|b1_7
                                              · rcases e48 G with r6_8|b6_8
                                                · exact Or.inl (fast9 32618341665 0 1 5 4 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                · rcases e21 G with r2_5|b2_5
                                                  · rcases e41 G with r4_11|b4_11
                                                    · exact Or.inl (fast9 94592363173665 0 1 5 4 11 10 2 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                                    · rcases e38 G with r4_8|b4_8
                                                      · exact Or.inl (fast9 35490600225 0 1 6 7 2 5 4 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 151067421590385 0 7 2 3 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                        · exact Or.inr (fast10 169687299293185 0 4 5 8 9 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 95138955731200 2 3 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                                              · exact Or.inr (fast10 106133819379745 0 1 7 6 3 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 113491635208225 0 1 9 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 74219024699425 0 1 10 11 3 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 95276392587520 2 3 6 7 11 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9))
                              · exact Or.inr (fast10 130105987989505 0 4 5 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 517100684065 0 1 2 3 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 35491583265 0 1 6 7 2 4 5 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_0 G r0_3))
                      · exact Or.inr (fast10 169833800147200 2 3 6 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10))
              · rcases e9 G with r0_11|b0_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167126899229985 0 1 6 7 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 95220556898560 2 3 6 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 176220766631425 0 4 5 9 8 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 95138954747905 0 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 95138954748160 2 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
    · rcases e50 G with r6_10|b6_10
      · rcases e5 G with r0_7|b0_7
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 113613025062945 0 1 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
          · rcases e29 G with r3_5|b3_5
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 113252252332065 0 1 3 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 6960111958305 0 1 3 8 9 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 94577444796705 0 1 3 8 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 509226596385 0 1 3 5 4 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 580949928225 0 1 6 7 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 57610702815265 0 1 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e21 G with r2_5|b2_5
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 7699137180705 0 1 3 2 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 113252253053985 0 1 3 2 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 113252250965025 0 1 5 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 7712022742305 0 1 8 3 2 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 123435364279585 0 1 8 9 2 3 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (fast10 62015042897185 0 1 11 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 6599338121505 0 1 5 4 3 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · exact Or.inr (fast10 57608404375585 0 1 11 10 8 9 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
                          · exact Or.inr (fast10 59734415276065 0 1 11 8 9 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 53139634550305 0 1 11 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e25 G with r2_9|b2_9
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 8059908797985 0 1 3 8 9 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 59669990770465 0 1 11 9 8 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 57608406468385 0 1 11 10 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 59954616205345 0 1 11 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))

theorem b910_390 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (b0_4 : G.blue 0 4) (r1_6 : G.red 1 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b2_7 : G.blue 2 7) (r3_11 : G.red 3 11) (r1_10 : G.red 1 10) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e37 G with r4_7|b4_7
    · exact Or.inl (fast9 443506067745 0 1 6 7 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 345328879905 0 1 5 4 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
      · rcases e19 G with r1_11|b1_11
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 158772899446800 1 6 7 5 4 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_1 G r1_11))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 141106858981665 0 1 5 4 9 8 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e29 G with r3_5|b3_5
              · rcases e16 G with r1_8|b1_8
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 158627757522960 1 5 4 9 8 7 6 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_1 G r1_11))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151002463629345 0 1 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 369488070945 0 1 5 4 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169623126411265 0 4 5 9 8 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 151002463629345 0 1 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e42 G with r5_6|b5_6
          · exact Or.inl (fast9 442436520225 0 1 6 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 57610954473505 0 1 11 10 8 9 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
  · rcases e29 G with r3_5|b3_5
    · rcases e37 G with r4_7|b4_7
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 140738934634785 0 1 5 4 7 6 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e17 G with r1_9|b1_9
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 225643548705 0 1 9 8 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · exact Or.inr (fast10 130041311791105 0 4 5 9 8 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 111276311840545 0 1 9 8 10 11 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e53 G with r7_9|b7_9
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 123515793606945 0 1 6 7 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e34 G with r3_10|b3_10
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 10258112282640 1 5 4 8 9 7 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_1 G r1_10))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 362508486945 0 1 5 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 151003584294945 0 1 6 7 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 435808127265 0 1 5 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e1 G with r0_3|b0_3
                        · rcases e33 G with r3_9|b3_9
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 148778791233825 0 1 6 7 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e28 G with r3_4|b3_4
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 443794098465 0 1 5 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 123434507995425 0 1 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 551738956065 0 1 5 4 3 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 169841599317505 0 4 5 6 7 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169532934326305 0 1 9 4 5 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 148806025027840 2 3 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                              · exact Or.inr (fast10 169339659814945 0 1 8 5 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169687718717185 0 4 5 8 9 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169840260489985 0 3 2 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169840260481825 0 1 2 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 74103913980160 2 3 10 11 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
        · rcases e9 G with r0_11|b0_11
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 167127214469745 0 2 3 5 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e17 G with r1_9|b1_9
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 167351085453345 0 1 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 167142953923185 0 2 3 8 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 167349112492065 0 1 9 8 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 158554455570465 0 1 9 8 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 158699628820545 0 7 6 1 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 140960833427745 0 1 9 8 3 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 148657508735265 0 1 9 8 3 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 167632577974305 0 1 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 148657414363425 0 1 9 8 3 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · rcases e15 G with r1_7|b1_7
                                            · rcases e33 G with r3_9|b3_9
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 158772060444705 0 1 4 5 3 9 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                                                · rcases e1 G with r0_3|b0_3
                                                  · rcases e34 G with r3_10|b3_10
                                                    · rcases e44 G with r5_8|b5_8
                                                      · exact Or.inl (fast9 148455549004065 0 1 4 5 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                      · rcases e31 G with r3_7|b3_7
                                                        · rcases e48 G with r6_8|b6_8
                                                          · exact Or.inl (fast9 148794897361185 0 1 6 8 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                          · rcases e49 G with r6_9|b6_9
                                                            · exact Or.inl (fast9 148730472851745 0 1 6 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                            · rcases e28 G with r3_4|b3_4
                                                              · rcases e42 G with r5_6|b5_6
                                                                · exact Or.inl (fast9 148434158053665 0 1 4 5 6 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                                · rcases e3 G with r0_5|b0_5
                                                                  · exact Or.inl (fast9 158331371223105 0 5 4 1 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                                  · rcases e22 G with r2_6|b2_6
                                                                    · exact Or.inl (fast9 158331406866465 0 1 4 5 3 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                                                                    · exact Or.inr (fast10 76311521593345 0 5 4 11 10 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 113912603418880 2 3 4 5 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_2 G b2_8))
                                                        · exact Or.inr (fast10 113912003764480 2 3 7 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8))
                                                    · exact Or.inr (fast10 9095284422145 0 4 5 9 8 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 7178058081025 0 3 2 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 158845075010145 0 2 3 5 4 1 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 92868470540545 0 4 5 10 11 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 158836484954145 0 1 4 5 3 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_0 G r0_11))
                                              · rcases e1 G with r0_3|b0_3
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 158699043911745 0 5 4 1 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 148804253320225 0 1 7 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 7177701206305 0 1 7 4 5 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 167416337661985 0 1 8 9 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 95146444076145 0 6 3 2 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 151004511404065 0 1 4 5 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 76529715576865 0 1 4 11 10 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 8068100499745 0 1 4 5 9 8 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 7178058072865 0 1 2 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 167559626240625 0 2 3 6 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e10 G with r1_2|b1_2
                            · rcases e28 G with r3_4|b3_4
                              · rcases e31 G with r3_7|b3_7
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 167560632873585 0 2 3 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 167126612918385 0 6 7 3 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 130041311791105 0 4 5 9 8 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 186197154668800 2 3 4 5 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                            · exact Or.inr (fast10 95138904408865 0 1 2 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 95138904417025 0 3 2 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · rcases e51 G with r6_11|b6_11
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 111050795288865 0 1 5 4 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 158357460897825 0 1 5 4 3 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 148434226262625 0 2 3 4 5 1 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                        · exact Or.inr (fast10 111276068503585 0 1 9 8 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 111275892447265 0 1 9 8 10 11 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))
                · exact Or.inr (fast10 111276287721505 0 1 9 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · rcases e22 G with r2_6|b2_6
            · rcases e15 G with r1_7|b1_7
              · rcases e33 G with r3_9|b3_9
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 433929353505 0 1 5 4 8 9 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 74101205006625 0 1 10 11 8 9 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 74036780497185 0 1 10 11 9 8 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 123146180397345 0 1 7 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 75866444282145 0 1 3 11 10 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 111338571462945 0 1 8 9 10 11 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 287871359265 0 1 8 9 3 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 74109794933025 0 1 10 11 3 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 287904782625 0 1 8 9 3 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 186398728664065 0 4 3 2 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 129743249770785 0 1 7 6 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 130032439263265 0 1 8 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e1 G with r0_3|b0_3
                            · rcases e12 G with r1_4|b1_4
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 27787483425 0 1 4 5 3 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 94560016419105 0 1 5 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 225357879585 0 1 9 8 3 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e41 G with r4_11|b4_11
                                          · exact Or.inl (fast9 94558137645345 0 1 5 4 11 10 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 129742510709025 0 1 4 5 3 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                                              · rcases e19 G with r1_11|b1_11
                                                · rcases e28 G with r3_4|b3_4
                                                  · rcases e44 G with r5_8|b5_8
                                                    · exact Or.inl (fast9 433930336545 0 1 4 5 8 9 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                                    · rcases e47 G with r5_11|b5_11
                                                      · exact Or.inl (fast9 94558138628385 0 1 4 5 11 10 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                                      · rcases e31 G with r3_7|b3_7
                                                        · rcases e58 G with r9_10|b9_10
                                                          · exact Or.inl (fast9 5787334240545 0 1 8 9 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                          · rcases e40 G with r4_10|b4_10
                                                            · exact Or.inl (fast9 92360990222625 0 1 4 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                            · rcases e46 G with r5_10|b5_10
                                                              · exact Or.inl (fast9 5499575822625 0 1 4 5 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                              · rcases e24 G with r2_8|b2_8
                                                                · exact Or.inl (fast9 654281164560 1 4 5 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_1 G r1_9))
                                                                · exact Or.inr (fast10 186398698243585 0 4 5 6 7 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                        · rcases e25 G with r2_9|b2_9
                                                          · exact Or.inl (fast9 436345128720 1 4 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_1 G r1_7))
                                                          · exact Or.inr (fast10 186334273734145 0 4 5 6 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 113905305329920 2 3 4 5 6 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
                                                · exact Or.inr (fast10 59954867863585 0 1 11 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 186107499446305 0 1 8 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186115431761665 0 4 5 9 8 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186059968479265 0 1 9 4 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186334560059425 0 1 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186333941539585 0 3 2 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186333941531425 0 1 2 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186333985400065 0 4 6 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186333740204065 0 1 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e10 G with r1_2|b1_2
              · rcases e1 G with r0_3|b0_3
                · rcases e21 G with r2_5|b2_5
                  · rcases e28 G with r3_4|b3_4
                    · rcases e33 G with r3_9|b3_9
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 22607784225 0 1 6 7 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 111051806898465 0 1 6 7 10 11 3 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 369426385185 0 1 6 3 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 111050733603105 0 1 6 3 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 88184277395745 0 1 9 8 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 225326422305 0 1 9 8 3 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_0 G r0_2))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 111566073664545 0 1 5 2 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 167276097914640 1 9 8 3 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_1 G r1_11))
                                            · exact Or.inr (fast10 57610702815265 0 1 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 186115549169665 0 4 5 9 8 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186093789153025 0 4 5 9 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186059967496225 0 1 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186333985400065 0 4 6 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186334555812865 0 4 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186334558946305 0 4 5 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186332934906625 0 3 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186332934898465 0 1 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e49 G with r6_9|b6_9
      · rcases e16 G with r1_8|b1_8
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 74109744613665 0 1 10 11 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 148806275703040 2 3 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
        · exact Or.inr (fast10 290067212065 0 1 8 9 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · exact Or.inr (fast10 167570920710400 2 3 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))

theorem b910_391 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (b0_4 : G.blue 0 4) (r1_6 : G.red 1 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b2_7 : G.blue 2 7) (r3_11 : G.red 3 11) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e6 G with r0_8|b0_8
    · rcases e33 G with r3_9|b3_9
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 111601554323745 0 1 6 7 10 11 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e29 G with r3_5|b3_5
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 550886537505 0 1 6 7 4 5 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 92947437610785 0 1 6 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e57 G with r8_11|b8_11
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 111600433658145 0 1 5 4 10 11 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 106132941388065 0 1 3 5 4 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 581267634465 0 1 3 5 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 111630499199265 0 1 3 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 452987995425 0 1 5 3 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 141179873432865 0 1 5 4 2 9 8 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 581266589985 0 1 5 3 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 444934931745 0 1 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 3662003279905 0 1 10 8 9 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 3661466413345 0 1 10 8 9 5 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 59954616205345 0 1 11 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 74248552579105 0 1 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 109432891113505 0 1 10 6 7 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · rcases e48 G with r6_8|b6_8
            · rcases e4 G with r0_6|b0_6
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 88549344175905 0 1 5 4 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (fast10 130041563848960 2 3 5 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7))
              · exact Or.inr (fast10 3661902149665 0 1 10 8 9 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 3317419378465 0 1 10 8 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 3661611296545 0 1 10 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
    · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e42 G with r5_6|b5_6
    · rcases e57 G with r8_11|b8_11
      · rcases e31 G with r3_7|b3_7
        · rcases e33 G with r3_9|b3_9
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 111080742619425 0 1 5 4 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e6 G with r0_8|b0_8
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 589574909985 0 1 3 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 140777307451425 0 1 3 7 6 5 4 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_0 G r0_8))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 148473888387105 0 1 3 7 6 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 53139348678945 0 1 11 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · exact Or.inr (fast10 57610695477025 0 1 11 10 8 9 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 74218487809825 0 1 10 11 7 6 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 3661611296545 0 1 10 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
        · exact Or.inr (fast10 3661611300385 0 1 10 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · exact Or.inr (fast10 74103369893665 0 1 10 11 8 9 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
    · exact Or.inr (fast10 3661335496225 0 1 10 8 9 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))

theorem b910_392 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (b0_4 : G.blue 0 4) (r1_6 : G.red 1 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r2_10 : G.red 2 10) (r2_9 : G.red 2 9) (r1_11 : G.red 1 11) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 57754430867745 0 1 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 436060031265 0 1 5 4 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
      · rcases e1 G with r0_3|b0_3
        · rcases e16 G with r1_8|b1_8
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 506861033505 0 1 6 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e20 G with r2_4|b2_4
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 113262588106785 0 1 8 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 435674191905 0 1 5 4 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 9229888165665 0 1 5 4 8 9 2 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 436093585185 0 1 5 4 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 148733009485825 0 4 5 9 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 130032439271680 2 3 8 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
          · exact Or.inr (fast10 130032439263265 0 1 8 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
        · exact Or.inr (fast10 132230862741505 0 3 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
  · rcases e4 G with r0_6|b0_6
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 94560301877025 0 1 5 4 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 57619284755745 0 1 11 10 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · rcases e34 G with r3_10|b3_10
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 73669584290385 0 2 10 11 1 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 74103369246480 1 3 10 11 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_1 G r1_6))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 75868602918705 0 5 1 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e10 G with r1_2|b1_2
                  · rcases e17 G with r1_9|b1_9
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 57690151736865 0 1 11 10 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 76454746416945 0 6 1 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 436094568225 0 1 4 5 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 94560302860065 0 1 4 5 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 4400352735825 0 2 3 10 1 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_1 G r1_10) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 57589220005665 0 1 11 10 3 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e27 G with r2_11|b2_11
                                          · rcases e20 G with r2_4|b2_4
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 92359136589345 0 1 3 10 11 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 95041334817825 0 1 3 2 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e24 G with r2_8|b2_8
                                                  · exact Or.inl (fast9 4769712191265 0 1 3 10 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 150884185350400 2 3 9 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                                            · exact Or.inr (fast10 111276319187200 2 3 9 8 10 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                                          · exact Or.inr (fast10 106215952844545 0 5 4 6 7 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 71031615293185 0 4 5 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 92773592086305 0 1 3 10 11 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e21 G with r2_5|b2_5
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 148434225161505 0 1 4 5 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                              · rcases e27 G with r2_11|b2_11
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 92361282565665 0 1 3 10 11 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 4400351622945 0 1 3 10 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                    · rcases e22 G with r2_6|b2_6
                                                      · rcases e53 G with r7_9|b7_9
                                                        · exact Or.inl (fast9 92842311562785 0 1 3 10 11 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                        · rcases e20 G with r2_4|b2_4
                                                          · rcases e54 G with r7_10|b7_10
                                                            · exact Or.inl (fast9 7698884289825 0 1 4 5 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                            · rcases e46 G with r5_10|b5_10
                                                              · exact Or.inl (fast9 4400350639905 0 1 3 10 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                              · rcases e30 G with r3_6|b3_6
                                                                · exact Or.inl (fast9 113249853080865 0 1 4 5 2 11 10 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_0 G r0_6))
                                                                · rcases e24 G with r2_8|b2_8
                                                                  · rcases e9 G with r0_11|b0_11
                                                                    · exact Or.inl (fast9 167125806511665 0 6 1 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                                    · exact Or.inr (fast10 186398446608385 0 4 5 7 6 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 92403657771265 0 4 5 10 11 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 148860690899200 2 3 8 6 7 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                                                      · exact Or.inr (fast10 92403656792065 0 5 4 10 11 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
                                                · exact Or.inr (fast10 186381522837760 2 3 8 6 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11))
                                            · exact Or.inr (fast10 111340461564160 2 3 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                        · exact Or.inr (fast10 111340461563905 0 3 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 113813757755425 0 1 8 6 7 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 167650632466465 0 1 7 6 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                            · exact Or.inr (fast10 113903952658465 0 1 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · exact Or.inr (fast10 74322104614945 0 1 10 11 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · exact Or.inr (fast10 111276037046305 0 1 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 129766005490465 0 1 2 3 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · rcases e3 G with r0_5|b0_5
            · rcases e15 G with r1_7|b1_7
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 113250580038225 0 2 7 6 1 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 277178705265 0 5 4 9 2 3 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 290063410545 0 5 8 9 2 3 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 57176594318625 0 1 11 10 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 57174715299105 0 1 11 10 2 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 57544122861345 0 1 11 10 9 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 94781489317665 0 1 9 8 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 436092470385 0 5 4 2 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e42 G with r5_6|b5_6
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 57681554441505 0 1 11 10 2 8 9 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 92923355603200 2 3 8 10 11 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                                          · exact Or.inr (fast10 150922841432320 2 3 8 9 5 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4))
                                    · exact Or.inr (fast10 129968009531425 0 1 9 8 3 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (fast10 74330155720960 2 3 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 111052975178865 0 5 4 2 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 95138954748160 2 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                        · exact Or.inr (fast10 129766146065185 0 1 2 3 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 148724421894400 2 3 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 76446938325025 0 1 7 11 10 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · rcases e10 G with r1_2|b1_2
              · rcases e7 G with r0_9|b0_9
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 111704348296305 0 6 7 2 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 111065583665185 0 1 8 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 113976958746625 0 5 4 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 129766146065185 0 1 2 3 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
    · rcases e34 G with r3_10|b3_10
      · rcases e21 G with r2_5|b2_5
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 73669584168720 1 3 10 11 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_1 G r1_6))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 167487383565840 1 6 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e12 G with r1_4|b1_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 74101079746320 1 3 10 11 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_1 G r1_4))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 167486547981840 1 4 5 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e1 G with r0_3|b0_3
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 8797223753505 0 1 6 7 4 5 2 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_3 G r3_10) (r3_0 G r0_3))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e48 G with r6_8|b6_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 132353716622625 0 1 4 5 2 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 9021125859105 0 1 9 8 6 7 2 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                · exact Or.inr (fast10 148668586197025 0 1 9 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 131942841357345 0 1 5 2 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 9897303574305 0 1 4 5 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 10110359668545 0 8 9 1 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 132353716622625 0 1 4 5 2 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                        · rcases e16 G with r1_8|b1_8
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 10183374112545 0 1 8 9 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 131942525736225 0 1 6 7 2 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                              · rcases e15 G with r1_7|b1_7
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e27 G with r2_11|b2_11
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 131942741939745 0 1 4 5 7 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                      · rcases e49 G with r6_9|b6_9
                                                        · exact Or.inl (fast9 132285865170465 0 1 7 6 9 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                        · rcases e53 G with r7_9|b7_9
                                                          · exact Or.inl (fast9 132286116828705 0 1 6 7 9 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                          · rcases e20 G with r2_4|b2_4
                                                            · rcases e29 G with r3_5|b3_5
                                                              · exact Or.inl (fast9 9896736490785 0 1 6 7 2 4 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_0 G r0_10))
                                                              · rcases e24 G with r2_8|b2_8
                                                                · rcases e33 G with r3_9|b3_9
                                                                  · exact Or.inl (fast9 10402415215905 0 1 4 5 2 8 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_0 G r0_10))
                                                                  · exact Or.inr (fast10 148806023921665 0 4 5 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                                · exact Or.inr (fast10 141246881481985 0 4 5 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 92923607261440 2 3 8 10 11 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                                                    · exact Or.inr (fast10 141036428093185 0 4 5 9 8 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 92786770059520 2 3 8 10 11 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                                                · exact Or.inr (fast10 167569127637025 0 1 7 4 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 92786770051105 0 1 8 10 11 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 148668586197025 0 1 9 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e31 G with r3_7|b3_7
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 94560301773840 1 4 5 2 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_1 G r1_6))
                                      · exact Or.inr (fast10 141036428093185 0 4 5 9 8 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 169623159988225 0 4 5 9 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169567293079585 0 1 9 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 144399390933025 0 1 10 8 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e27 G with r2_11|b2_11
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 7698280319265 0 1 4 5 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 74174095172880 1 3 10 11 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 4979309951265 0 1 3 10 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 4914885441825 0 1 3 10 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · rcases e8 G with r0_10|b0_10
                                          · rcases e20 G with r2_4|b2_4
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 9897873990945 0 1 4 5 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 95138954747905 0 3 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 148462428758785 0 3 2 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 169614825037825 0 3 8 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 144399390933025 0 1 10 8 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 148668587180065 0 1 9 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 141100856058625 0 3 2 8 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 70886730572545 0 3 2 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 132231747477505 0 3 8 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 140761553650465 0 1 2 3 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148806025019425 0 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 148462426543105 0 4 5 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 148733009485825 0 4 5 9 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_393 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (b0_4 : G.blue 0 4) (r1_6 : G.red 1 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r2_10 : G.red 2 10) (r2_9 : G.red 2 9) (r1_11 : G.red 1 11) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e35 G with r3_11|b3_11
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 150856437924465 0 2 9 8 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 150857874145905 0 2 9 8 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e50 G with r6_10|b6_10
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 9897623564865 0 2 3 1 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_0 G r0_10))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 76418037856545 0 1 3 11 10 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 76446223579425 0 1 3 11 10 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e47 G with r5_11|b5_11
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 129743532886305 0 1 5 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 150976698135585 0 1 3 2 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 151002467546145 0 1 3 2 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 78067878876705 0 1 5 11 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 94558121855265 0 1 4 5 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 131941552960545 0 1 3 2 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 76278773352225 0 1 5 11 10 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                                      · exact Or.inr (fast10 167635258135585 0 1 4 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 371955300385 0 1 4 5 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 573220471585 0 1 2 3 8 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 167570889253120 2 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e16 G with r1_8|b1_8
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 132229309162785 0 1 8 9 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                        · exact Or.inr (fast10 75894659119105 0 4 5 11 10 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e1 G with r0_3|b0_3
                          · rcases e29 G with r3_5|b3_5
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 10402550268705 0 1 2 3 5 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 10376780858145 0 1 2 3 5 4 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 10447093777185 0 1 2 3 5 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 r9_10 (r10_0 G r0_10))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 95041586479905 0 1 2 3 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 5978698586145 0 1 5 4 10 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) r6_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 113540301586465 0 1 8 9 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 148860690890785 0 1 8 6 7 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 290067212065 0 1 8 9 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · exact Or.inr (fast10 290033412385 0 1 8 9 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 564378879265 0 1 8 3 2 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 573220471585 0 1 2 3 8 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 167416337670400 2 3 8 9 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
    · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
  · exact Or.inr (fast10 169623294207745 0 4 5 9 8 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
end WildCycles.Offset
