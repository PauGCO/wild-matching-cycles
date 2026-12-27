import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_207 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (r0_6 : G.red 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · exact Or.inl (fast9 74111959192065 0 2 10 11 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
  · rcases e23 G with r2_7|b2_7
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 59405991167265 0 1 11 3 2 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
      · rcases e54 G with r7_10|b7_10
        · rcases e12 G with r1_4|b1_4
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 87963233117985 0 1 4 5 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 9167343651105 0 1 4 5 9 8 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 6620847474465 0 1 4 5 8 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e31 G with r3_7|b3_7
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 6895721187105 0 1 4 9 8 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 5499861038625 0 1 4 5 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e22 G with r2_6|b2_6
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 40924042785 0 1 4 5 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 70409664026145 0 1 4 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 94590363255585 0 1 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 186093794701840 1 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 131981124003105 0 1 4 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · exact Or.inr (fast10 185956607407120 1 9 3 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 113251996357665 0 1 4 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 57836035278625 0 1 11 10 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 92361275434785 0 1 4 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 186187679023120 1 6 7 3 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 92374160140065 0 1 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e20 G with r2_4|b2_4
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 8068251451905 0 2 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e8 G with r0_10|b0_10
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 78436991250945 0 2 3 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 10411839997185 0 6 7 3 2 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 9930811000065 0 6 7 3 2 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 113251998454785 0 5 4 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 94590363255585 0 1 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 111052977304065 0 2 4 5 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 186093794701840 1 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 105898738008865 0 1 2 3 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 150994709149185 0 6 7 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 94590363386625 0 4 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 289786193185 0 1 8 9 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 186033665163280 1 8 9 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 105585481831425 0 5 4 2 3 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 169768583889025 0 5 4 6 7 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8) b1_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 76310982439425 0 2 3 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e55 G with r7_11|b7_11
                  · rcases e32 G with r3_8|b3_8
                    · rcases e43 G with r5_7|b5_7
                      · rcases e9 G with r0_11|b0_11
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 363083477505 0 2 3 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 111069742313985 0 2 3 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 167156675273985 0 6 7 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 167144296231425 0 2 3 8 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 186093189748240 1 6 7 9 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 186367275791905 0 1 6 5 4 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186368064321040 1 6 7 5 4 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 186397322667280 1 6 5 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 148848972616720 1 5 4 2 3 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
        · rcases e21 G with r2_5|b2_5
          · rcases e38 G with r4_8|b4_8
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167156676690945 0 6 7 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e28 G with r3_4|b3_4
                · rcases e44 G with r5_8|b5_8
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 32369755425 0 1 4 3 2 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3330898547745 0 1 10 2 3 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 32368899105 0 1 3 2 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 444685627905 0 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 186094613573665 0 1 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 130430979446800 1 4 5 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_1 G b1_9))
                      · exact Or.inr (fast10 186034485002305 0 8 9 1 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186043073953825 0 1 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186025895084065 0 1 9 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903371572225 0 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 57901904822305 0 1 11 10 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 185957174621200 1 9 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
    · rcases e40 G with r4_10|b4_10
      · rcases e57 G with r8_11|b8_11
        · rcases e6 G with r0_8|b0_8
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 75868608541185 0 2 3 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 76454720582145 0 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e41 G with r4_11|b4_11
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 6629437551105 0 2 3 5 4 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 70401114059265 0 2 3 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 111083041063425 0 2 5 4 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 76310982439425 0 2 3 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 59405991167265 0 1 11 3 2 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 186368632518160 1 5 4 6 7 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 363079558945 0 1 5 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 108884014421025 0 1 10 2 3 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 169737954284560 1 6 7 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 663122904865 0 1 5 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 59405991167265 0 1 11 3 2 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
          · exact Or.inr (fast10 176511682573840 1 5 4 6 7 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_1 G b1_11))
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 59405991167265 0 1 11 3 2 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · exact Or.inr (fast10 185956354765840 1 9 3 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))

theorem b910_208 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (_b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (r7_10 : G.red 7 10) (r4_9 : G.red 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · exact Or.inl (fast9 76373118431745 0 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
  · rcases e12 G with r1_4|b1_4
    · exact Or.inl (fast9 130038725052705 0 1 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
    · rcases e23 G with r2_7|b2_7
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 63116696428800 2 3 11 5 4 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10))
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 150921399333120 2 7 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e53 G with r7_9|b7_9
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 57682762932480 2 3 11 10 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
              · rcases e32 G with r3_8|b3_8
                · rcases e55 G with r7_11|b7_11
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 148724255105280 2 3 8 9 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 150922741489920 2 3 8 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 76447734116865 0 2 3 11 10 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 126806225094945 0 1 10 8 9 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e33 G with r3_9|b3_9
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 53148190263585 0 1 11 3 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 131963742611745 0 1 7 6 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 57755868668160 2 3 11 10 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150931425473025 0 2 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169325671839265 0 1 7 6 4 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 129756666300705 0 1 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 290069304865 0 1 8 9 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e41 G with r4_11|b4_11
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 132304588911105 0 2 3 8 9 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 76384537018465 0 4 5 11 10 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 167350808215585 0 1 9 8 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                              · exact Or.inr (fast10 73669585560865 0 1 10 11 2 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e8 G with r0_10|b0_10
                      · rcases e24 G with r2_8|b2_8
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 10258537132545 0 2 3 8 9 4 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_10 (r10_0 G r0_10))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 10403216643105 0 1 7 2 3 8 9 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_0 G r0_10))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 63189169489185 0 1 11 3 2 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 57627589812480 2 3 11 10 4 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 10403753505825 0 1 3 2 7 8 9 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_0 G r0_10))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 57696448815360 2 3 11 10 5 4 9 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_7 G r7_9) r7_8 (r8_2 G r2_8))
                                      · exact Or.inr (fast10 111778541347600 1 3 2 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 148436657857825 0 1 4 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 140963417711905 0 1 9 8 2 3 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 57619536748800 2 3 11 10 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                        · exact Or.inr (fast10 169696425082945 0 5 4 1 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 74257669313025 0 2 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 93022132043905 0 5 4 10 11 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 92360715503905 0 1 4 10 11 7 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_0 G b0_5))
                · rcases e51 G with r6_11|b6_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 80781439414785 0 2 3 11 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 59954858369280 2 3 11 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                      · exact Or.inr (fast10 169548137846305 0 1 9 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 57692422283520 2 3 11 10 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                      · exact Or.inr (fast10 167349280855585 0 1 9 8 3 2 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                    · exact Or.inr (fast10 167632745746465 0 1 4 5 3 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
            · rcases e24 G with r2_8|b2_8
              · rcases e40 G with r4_10|b4_10
                · rcases e32 G with r3_8|b3_8
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 57764364099840 2 3 11 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 130032685359360 2 3 8 9 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 151002463629825 0 2 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 130030135249185 0 1 8 9 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e18 G with r1_10|b1_10
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 3669781420065 0 1 10 4 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 289214540065 0 1 8 9 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 76447734116865 0 2 3 11 10 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 76448709869665 0 4 5 11 10 1 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 132230611505185 0 1 8 9 7 6 11 10 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_0 G b0_5))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 130030135249185 0 1 8 9 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 169614005174305 0 1 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 57682762932480 2 3 11 10 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                    · exact Or.inr (fast10 582408693025 0 1 4 5 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · rcases e57 G with r8_11|b8_11
                  · rcases e16 G with r1_8|b1_8
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 9085741500705 0 1 8 9 4 5 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 131955437889825 0 1 8 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167415409608225 0 1 8 9 4 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 186024789041185 0 1 9 7 6 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e9 G with r0_11|b0_11
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 167140632056865 0 1 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 164116605994785 0 1 8 9 10 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 92565309724705 0 1 9 10 11 5 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 185818594961185 0 1 6 7 5 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 509115323425 0 1 4 2 3 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                    · exact Or.inr (fast10 167414984015905 0 1 8 9 7 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                  · exact Or.inr (fast10 92868092035105 0 1 4 10 11 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
              · exact Or.inr (fast10 582408689185 0 1 4 5 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
      · rcases e32 G with r3_8|b3_8
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 63116696428800 2 3 11 5 4 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10))
          · rcases e34 G with r3_10|b3_10
            · rcases e28 G with r3_4|b3_4
              · rcases e57 G with r8_11|b8_11
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 4832644008225 0 1 7 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3733400815905 0 1 10 7 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 74101079642625 0 2 10 11 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                        · exact Or.inr (fast10 73669549664545 0 1 10 11 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 63043795165440 2 3 11 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 169476532237840 1 9 8 6 7 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 73669869402145 0 1 10 11 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e29 G with r3_5|b3_5
                  · rcases e25 G with r2_9|b2_9
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 9238479190305 0 1 3 5 4 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                      · exact Or.inr (fast10 141464503198480 1 3 2 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 88470324447265 0 1 4 5 11 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 88186858534945 0 1 9 8 11 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e18 G with r1_10|b1_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 126878702668065 0 1 10 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 70577491965985 0 1 9 11 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 73669868419105 0 1 10 11 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 94560588101665 0 1 4 5 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 225362662945 0 1 9 8 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_209 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (r7_10 : G.red 7 10) (b4_9 : G.blue 4 9) (r3_7 : G.red 3 7) (r5_9 : G.red 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 371250661665 0 1 4 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
  · rcases e2 G with r0_4|b0_4
    · exact Or.inl (fast9 6005447012865 0 2 3 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 150994682323200 2 3 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 57682761949440 2 3 11 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
        · rcases e55 G with r7_11|b7_11
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 95138903765505 0 2 3 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · rcases e32 G with r3_8|b3_8
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 150922740506880 2 3 8 9 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e16 G with r1_8|b1_8
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 123434759653665 0 1 8 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 6886716901665 0 1 8 9 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 131955974752545 0 1 8 3 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 95946885073185 0 1 8 9 11 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 76072635308065 0 1 9 11 10 5 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 151076642947105 0 1 4 7 6 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 94572898175265 0 1 8 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · exact Or.inr (fast10 148640306390305 0 1 9 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e59 G with r9_11|b9_11
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 126878702668065 0 1 10 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 149079724143105 0 2 3 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 151068016124160 2 3 6 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_2 G r2_10))
                            · exact Or.inr (fast10 113976391499905 0 6 7 4 5 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 10330528293120 2 3 6 7 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 94848072220705 0 1 8 9 11 10 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                        · exact Or.inr (fast10 94845773903905 0 1 8 9 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 126878702668065 0 1 10 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 3740922054945 0 1 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 94845931067425 0 1 8 9 11 10 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 94845773903905 0 1 8 9 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e25 G with r2_9|b2_9
                          · rcases e48 G with r6_8|b6_8
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 57755877515520 2 3 11 10 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                              · exact Or.inr (fast10 289501710625 0 1 8 9 4 7 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_0 G b0_5))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e43 G with r5_7|b5_7
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 76375532777985 0 2 3 11 10 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 76384536035425 0 5 4 11 10 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 290323789345 0 1 8 9 4 2 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                              · exact Or.inr (fast10 140960921642785 0 1 9 8 6 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 290038834465 0 1 8 9 2 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 225614325025 0 1 9 8 2 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
              · rcases e23 G with r2_7|b2_7
                · rcases e15 G with r1_7|b1_7
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 130039530162465 0 1 7 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 509115323425 0 1 4 2 3 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                  · exact Or.inr (fast10 509392147585 0 5 4 2 3 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 298661930785 0 1 4 9 8 3 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
          · rcases e34 G with r3_10|b3_10
            · rcases e18 G with r1_10|b1_10
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 3669785348385 0 1 10 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e6 G with r0_8|b0_8
                  · rcases e30 G with r3_6|b3_6
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 73703618533665 0 1 10 11 3 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                      · exact Or.inr (fast10 76592997402640 1 6 7 11 10 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 92360708622625 0 1 5 10 11 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 93022133420065 0 1 5 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e32 G with r3_8|b3_8
                · rcases e6 G with r0_8|b0_8
                  · rcases e30 G with r3_6|b3_6
                    · rcases e58 G with r9_10|b9_10
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 61063244562465 0 1 11 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 8285864351265 0 1 7 6 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 7186896925185 0 2 3 6 7 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 9304308463905 0 1 3 6 7 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                              · exact Or.inr (fast10 148436660073505 0 1 3 2 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e24 G with r2_8|b2_8
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 589827551265 0 1 3 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 131955437889825 0 1 8 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · exact Or.inr (fast10 111340493996065 0 1 8 9 10 11 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 148870445335585 0 1 4 2 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 148848970642465 0 1 3 2 4 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e16 G with r1_8|b1_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 6886716901665 0 1 8 9 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 92360708622625 0 1 5 10 11 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                        · exact Or.inr (fast10 169541804254480 1 8 9 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 158555278304545 0 1 9 8 2 3 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_0 G b0_4))
                  · exact Or.inr (fast10 74330154729505 0 1 10 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 140963410826785 0 1 9 8 3 2 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 148436656874785 0 1 5 4 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_210 (r0_2 : G.red 0 2) (_b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (_b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (r7_10 : G.red 7 10) (b4_9 : G.blue 4 9) (r3_7 : G.red 3 7) (b5_9 : G.blue 5 9) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · exact Or.inl (fast9 127557676599585 0 1 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
  · rcases e59 G with r9_11|b9_11
    · exact Or.inl (fast9 94847641880865 0 1 8 9 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e20 G with r2_4|b2_4
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 4412283578145 0 1 8 10 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
        · rcases e1 G with r0_3|b0_3
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 148448112317985 0 1 8 7 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
            · rcases e34 G with r3_10|b3_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 9085550360865 0 1 8 9 6 7 3 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e40 G with r4_10|b4_10
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 7710545713185 0 1 8 7 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 148446959212065 0 1 8 5 4 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 5511524550945 0 1 8 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167139726546465 0 1 8 7 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 6611112794145 0 1 8 7 6 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 186023763273505 0 1 9 4 5 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 169874603594785 0 1 6 2 3 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 92371869526305 0 1 8 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · exact Or.inr (fast10 76072636287265 0 1 9 11 10 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 113593466259745 0 1 5 4 9 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 92373874927905 0 1 8 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e46 G with r5_10|b5_10
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 6611839256865 0 1 8 4 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 123579231676705 0 1 5 4 8 9 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 129948670273825 0 1 9 4 5 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
      · rcases e34 G with r3_10|b3_10
        · rcases e33 G with r3_9|b3_9
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 113539607976225 0 1 8 9 3 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e46 G with r5_10|b5_10
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 7710549038625 0 1 8 7 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                · rcases e32 G with r3_8|b3_8
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 5511523567905 0 1 8 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 129756414642465 0 1 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 76074441152545 0 1 9 11 10 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 158909666190625 0 1 5 4 2 3 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_0 G b0_6))
              · exact Or.inr (fast10 76075051190305 0 1 9 11 10 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 129756414642465 0 1 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 151114300548385 0 1 5 4 2 3 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
        · exact Or.inr (fast10 167332098176545 0 1 9 5 4 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))

theorem b910_211 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (_b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (r7_10 : G.red 7 10) (b4_9 : G.blue 4 9) (r3_7 : G.red 3 7) (b5_9 : G.blue 5 9) (b1_8 : G.blue 1 8) (r0_7 : G.red 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 62017448723745 0 1 11 3 2 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
    · rcases e34 G with r3_10|b3_10
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (fast9 58783472566305 0 1 11 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 60771102918945 0 1 11 9 8 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e28 G with r3_4|b3_4
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 57211388055585 0 1 11 10 3 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 57197690587425 0 1 11 10 8 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 57211385966625 0 1 11 10 5 4 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                    · exact Or.inr (fast10 427793335585 0 1 8 3 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 94848354353185 0 1 8 9 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e43 G with r5_7|b5_7
              · rcases e50 G with r6_10|b6_10
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 131942741928225 0 1 4 5 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 60028341994785 0 1 11 3 2 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 59376052684065 0 1 11 3 2 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 60501459485985 0 1 11 3 2 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 59955864421665 0 1 11 3 2 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                            · exact Or.inr (fast10 582407706145 0 1 5 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 141246878401825 0 1 4 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 151114300544545 0 1 5 4 3 2 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
              · exact Or.inr (fast10 290355373345 0 1 8 9 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e51 G with r6_11|b6_11
        · rcases e47 G with r5_11|b5_11
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 59376048375585 0 1 11 5 4 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
            · exact Or.inr (fast10 7984521962785 0 1 8 9 2 3 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 148722009793825 0 1 8 9 2 3 10 11 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 167469536015905 0 1 5 4 9 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
  · rcases e25 G with r2_9|b2_9
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 76384114325025 0 1 3 11 10 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
      · rcases e40 G with r4_10|b4_10
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 4834254358305 0 1 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 4834256455425 0 5 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
            · rcases e50 G with r6_10|b6_10
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 113475586118145 0 2 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e23 G with r2_7|b2_7
                  · rcases e55 G with r7_11|b7_11
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 75903085720065 0 2 3 11 10 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 61127053943040 2 3 11 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 93013693128960 2 5 4 10 11 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 r7_8 (r8_9 G) (r9_2 G r2_9))
                          · exact Or.inr (fast10 298945046305 0 1 4 9 8 3 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74185091077665 0 1 10 11 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · exact Or.inr (fast10 148733008478305 0 5 4 9 8 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 371955300385 0 1 4 5 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 57829325349120 2 3 11 10 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e27 G with r2_11|b2_11
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 93013693128960 2 5 4 10 11 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 r7_8 (r8_9 G) (r9_2 G r2_9))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 111276562870785 0 2 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 186032353211920 1 8 9 4 5 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 151075647665185 0 1 3 2 5 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                  · exact Or.inr (fast10 76527836799760 1 3 2 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
        · rcases e43 G with r5_7|b5_7
          · rcases e32 G with r3_8|b3_8
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 581167180065 0 1 4 5 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 111070279053825 0 2 3 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                · rcases e23 G with r2_7|b2_7
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74185091077665 0 1 10 11 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 111276562870785 0 2 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e27 G with r2_11|b2_11
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 113903609729280 2 4 5 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e6 G with r0_8|b0_8
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 70739999404545 0 2 3 11 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 132393172223265 0 1 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 130331940237825 0 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 186032352228880 1 8 9 5 4 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 132375992355105 0 1 7 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 662306248225 0 1 7 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 94845931067425 0 1 8 9 11 10 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 130030303025185 0 1 8 9 4 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 3741089830945 0 1 10 4 5 9 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_0 G b0_6))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 129968260534785 0 2 9 8 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 106215707714320 1 3 2 7 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 94560587118625 0 1 5 4 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e23 G with r2_7|b2_7
              · rcases e27 G with r2_11|b2_11
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 131942741928225 0 1 4 5 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 75894496899585 0 2 3 11 10 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                      · rcases e55 G with r7_11|b7_11
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 126462459939105 0 1 10 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113903690330625 0 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 113903609729280 2 4 5 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 95138625898785 0 1 7 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 726727558945 0 1 7 6 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 3741089827105 0 1 10 4 5 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 148797431099425 0 1 3 8 9 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 167486719209505 0 1 3 8 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                · exact Or.inr (fast10 113262760314145 0 1 8 3 2 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 371954317345 0 1 5 4 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 111276562870785 0 2 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e27 G with r2_11|b2_11
              · rcases e24 G with r2_8|b2_8
                · rcases e59 G with r9_11|b9_11
                  · rcases e6 G with r0_8|b0_8
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 109369463165985 0 1 10 2 3 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 106070928479265 0 1 4 2 3 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 132393172223265 0 1 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 9240892888065 0 5 4 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 111640209027585 0 2 6 7 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 94873545880065 0 2 3 9 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 57619547226145 0 1 11 10 4 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 298913589025 0 1 4 9 8 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 92868375150625 0 1 4 10 11 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 186033915838480 1 8 9 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 130041274970625 0 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 290355369505 0 1 8 9 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 169539677812240 1 8 9 5 4 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 57838018035745 0 1 11 10 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 94848355336225 0 1 8 9 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 436384248865 0 1 3 2 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 94560592540705 0 1 3 2 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e34 G with r3_10|b3_10
      · rcases e29 G with r3_5|b3_5
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 7733361464865 0 1 4 5 3 2 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
          · rcases e40 G with r4_10|b4_10
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 7251788378625 0 2 3 5 4 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e50 G with r6_10|b6_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 78437242909185 0 2 3 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 7724905869825 0 2 3 5 4 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 148434880710945 0 1 7 3 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 57177161429505 0 2 11 10 4 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 78067881357825 0 2 3 11 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 53283536607265 0 1 11 5 4 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 7114886296065 0 2 3 5 4 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 6599339227425 0 1 3 5 4 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · exact Or.inr (fast10 151321986664225 0 1 4 5 6 7 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 95039214072865 0 1 3 2 11 10 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 129779152269825 0 2 3 5 4 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 7733362701345 0 1 3 2 5 4 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                      · exact Or.inr (fast10 151075646801185 0 1 4 5 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (fast10 113546195706640 1 3 2 9 8 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
            · rcases e30 G with r3_6|b3_6
              · rcases e57 G with r8_11|b8_11
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 130396616405505 0 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 132313245561345 0 2 3 6 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 131968574437665 0 1 3 6 7 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e27 G with r2_11|b2_11
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 131969585590785 0 2 3 5 4 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 95140303614465 0 2 3 6 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · exact Or.inr (fast10 167469539341345 0 1 3 2 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                            · exact Or.inr (fast10 95245354611745 0 1 3 2 11 10 4 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 b6_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 186093793714960 1 3 2 9 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 57864070957345 0 1 11 10 4 5 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_0 G b0_9))
                · rcases e23 G with r2_7|b2_7
                  · rcases e11 G with r1_3|b1_3
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 9239883954465 0 1 3 6 7 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                      · exact Or.inr (fast10 111633082089505 0 1 5 4 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 132310930895905 0 1 3 2 9 8 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 92868366764065 0 1 4 10 11 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 57655815411745 0 1 11 10 4 5 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
        · rcases e51 G with r6_11|b6_11
          · rcases e58 G with r9_10|b9_10
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 127915266159105 0 2 3 10 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 53137512166945 0 1 11 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 57518378808865 0 1 11 10 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
          · rcases e40 G with r4_10|b4_10
            · rcases e43 G with r5_7|b5_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 75907112251905 0 2 3 11 10 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                · exact Or.inr (fast10 53438056855585 0 1 11 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e8 G with r0_10|b0_10
                · rcases e58 G with r9_10|b9_10
                  · rcases e37 G with r4_7|b4_7
                    · rcases e6 G with r0_8|b0_8
                      · rcases e57 G with r8_11|b8_11
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 151076632277505 0 2 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 8286065874465 0 1 4 7 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 78501667418625 0 2 3 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 186032354448400 1 8 9 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 53137512166945 0 1 11 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 53438056855585 0 1 11 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 290354390305 0 1 8 9 2 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 57518378808865 0 1 11 10 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                · exact Or.inr (fast10 169612695069985 0 1 8 9 2 3 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_6 b6_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 167332100396065 0 1 9 2 3 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
      · exact Or.inr (fast10 57655818737185 0 1 11 10 3 2 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))

theorem b910_212 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (r7_10 : G.red 7 10) (b4_9 : G.blue 4 9) (r3_7 : G.red 3 7) (b5_9 : G.blue 5 9) (b1_8 : G.blue 1 8) (b0_7 : G.blue 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e29 G with r3_5|b3_5
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 95212717482240 2 3 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
      · rcases e30 G with r3_6|b3_6
        · rcases e57 G with r8_11|b8_11
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 113902537224705 0 2 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 8798077147425 0 1 4 5 3 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 115471328682240 2 3 6 7 8 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 r8_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 58293024229665 0 1 11 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 130468814258305 0 7 6 4 5 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11) b1_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e18 G with r1_10|b1_10
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 73669433194785 0 1 10 11 4 5 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 161629374799905 0 1 10 7 6 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 176511968872225 0 1 5 4 6 7 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 74103914954785 0 1 10 11 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e38 G with r4_8|b4_8
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167153420808705 0 2 3 5 4 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3321091229985 0 1 10 7 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 186260433945985 0 7 6 3 2 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 436630488865 0 1 5 4 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e25 G with r2_9|b2_9
      · rcases e22 G with r2_6|b2_6
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 93012624810240 2 3 7 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
          · rcases e10 G with r1_2|b1_2
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 129743724233505 0 1 2 3 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150931056390945 0 1 2 9 8 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e19 G with r1_11|b1_11
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 59671859726625 0 1 11 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 169905203970145 0 7 6 4 5 1 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169832189526145 0 7 6 4 5 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 509647274785 0 1 2 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 290604808225 0 1 8 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 290606048545 0 1 8 9 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e34 G with r3_10|b3_10
    · rcases e18 G with r1_10|b1_10
      · rcases e30 G with r3_6|b3_6
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 3596615715105 0 1 10 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 111341281411105 0 1 8 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 74248710281505 0 1 10 11 3 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 126878702668065 0 1 10 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 88376085874465 0 1 5 4 11 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e7 G with r0_9|b0_9
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 74322093822465 0 2 10 11 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e27 G with r2_11|b2_11
            · rcases e24 G with r2_8|b2_8
              · rcases e46 G with r5_10|b5_10
                · rcases e20 G with r2_4|b2_4
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 93013694112000 2 4 5 10 11 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 r7_8 (r8_9 G) (r9_2 G r2_9))
                    · exact Or.inr (fast10 74148489828385 0 1 10 11 4 5 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 290603829025 0 1 8 9 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 113540304535585 0 1 8 9 4 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 372205979425 0 1 5 4 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 105843714787105 0 1 8 9 4 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 113976138858625 0 7 6 5 4 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e23 G with r2_7|b2_7
      · rcases e25 G with r2_9|b2_9
        · rcases e22 G with r2_6|b2_6
          · rcases e24 G with r2_8|b2_8
            · rcases e33 G with r3_9|b3_9
              · rcases e10 G with r1_2|b1_2
                · rcases e30 G with r3_6|b3_6
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53358073235745 0 1 11 3 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10412410037025 0 1 2 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 169759177441345 0 7 6 1 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 113540296179745 0 1 8 9 4 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 111053518619425 0 1 2 3 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 130030312640545 0 1 8 9 3 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 129755434734625 0 1 8 2 3 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 94560838776865 0 1 5 4 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 148722000946465 0 1 8 9 2 3 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_0 G b0_6))
      · exact Or.inr (fast10 94560587118625 0 1 5 4 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_213 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (_b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (r7_10 : G.red 7 10) (b4_9 : G.blue 4 9) (b3_7 : G.blue 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · rcases e20 G with r2_4|b2_4
    · rcases e45 G with r5_9|b5_9
      · exact Or.inl (fast9 57682761949440 2 3 11 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
      · rcases e6 G with r0_8|b0_8
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 113290500068385 0 1 4 2 3 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
          · rcases e58 G with r9_10|b9_10
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 57545859866880 2 3 11 10 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 113290502165505 0 5 4 2 3 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
                · rcases e18 G with r1_10|b1_10
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 108892570801185 0 1 10 2 3 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 3888103057185 0 1 10 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 74240237766945 0 1 10 11 8 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 144074682496545 0 1 10 5 4 2 3 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_0 G r0_8))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 162063074756385 0 1 10 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e21 G with r2_5|b2_5
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 73705941653025 0 1 10 11 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 186180230643745 0 1 4 8 9 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 185818882991905 0 1 4 6 7 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176293530529825 0 1 4 5 9 8 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 111053262522145 0 1 4 5 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e27 G with r2_11|b2_11
                              · rcases e1 G with r0_3|b0_3
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 148732033143585 0 1 2 9 8 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 106133031830305 0 1 2 3 6 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 123517224067105 0 1 4 5 9 8 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                              · exact Or.inr (fast10 123514841700385 0 1 4 5 9 8 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 132310934720545 0 1 4 5 9 8 11 10 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_0 G b0_6))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 73705942636065 0 1 10 11 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 436379813665 0 1 4 5 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 78655430603265 0 2 3 11 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e32 G with r3_8|b3_8
                          · rcases e10 G with r1_2|b1_2
                            · rcases e33 G with r3_9|b3_9
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 132302977919265 0 1 7 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 8286607049505 0 1 2 5 4 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 113290503148545 0 4 5 2 3 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 129782436102945 0 1 2 6 7 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 73669521536545 0 1 10 11 6 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 169464247313680 1 9 4 5 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 74218740477985 0 1 10 11 6 7 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e48 G with r6_8|b6_8
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 131963742611745 0 1 7 6 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 57206121242880 2 3 11 10 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                    · exact Or.inr (fast10 589864321825 0 1 2 3 7 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                · exact Or.inr (fast10 589927236385 0 1 2 3 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                              · exact Or.inr (fast10 123799590683425 0 1 2 3 7 6 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                          · exact Or.inr (fast10 74321819103265 0 1 10 11 6 7 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · exact Or.inr (fast10 74287459366945 0 1 10 11 6 7 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_0 G b0_5))
                    · exact Or.inr (fast10 73669334885665 0 1 10 11 2 3 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
            · rcases e27 G with r2_11|b2_11
              · rcases e19 G with r1_11|b1_11
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 52817368073505 0 1 11 3 2 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 58864254845985 0 1 11 2 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 61613285594145 0 1 11 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 63116691916065 0 1 11 3 2 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e21 G with r2_5|b2_5
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 52817367090465 0 1 11 3 2 5 4 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_7 r7_8 (r8_0 G r0_8))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 57201725475105 0 1 11 10 7 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 59413691926305 0 1 11 6 7 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 169687587684385 0 1 4 8 9 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 11615609251105 0 1 4 5 2 3 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 11649650225185 0 1 4 5 6 7 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 61611310413345 0 1 11 5 4 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 57201724492065 0 1 11 10 7 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · exact Or.inr (fast10 436379813665 0 1 4 5 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 76281206048545 0 1 5 11 10 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e29 G with r3_5|b3_5
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 95212717359360 2 4 5 3 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
                    · exact Or.inr (fast10 186368633497360 1 4 5 6 7 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 57520793485345 0 1 11 10 9 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 111328136234785 0 1 4 9 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e18 G with r1_10|b1_10
          · rcases e25 G with r2_9|b2_9
            · rcases e21 G with r2_5|b2_5
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 126462459939105 0 1 10 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e40 G with r4_10|b4_10
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 73703618533665 0 1 10 11 3 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 3879971588385 0 1 10 4 5 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e10 G with r1_2|b1_2
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 95683291398945 0 1 2 3 11 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 95212714083105 0 1 2 3 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 132237748691745 0 1 2 9 8 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 3742074177825 0 1 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 126878702668065 0 1 10 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 73688762771745 0 1 10 11 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 141400644800545 0 1 5 4 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 149095582031905 0 1 5 4 6 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 141399000639265 0 1 5 4 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 162143610865185 0 1 10 4 5 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 176293529546785 0 1 5 4 9 8 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 663127343905 0 1 2 3 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 148732033143585 0 1 2 9 8 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · exact Or.inr (fast10 663127343905 0 1 2 3 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 123517223084065 0 1 5 4 9 8 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 74175427418145 0 1 10 11 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 113912535580705 0 1 5 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 129951085207585 0 1 9 5 4 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
              · exact Or.inr (fast10 663156708385 0 1 5 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e27 G with r2_11|b2_11
            · rcases e47 G with r5_11|b5_11
              · rcases e25 G with r2_9|b2_9
                · rcases e10 G with r1_2|b1_2
                  · rcases e55 G with r7_11|b7_11
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 96311957275425 0 1 2 3 11 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 128644480058145 0 1 2 3 10 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 88542365813025 0 1 4 5 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 123434768605440 2 3 8 9 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 148457164653345 0 1 2 3 8 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 127557685551360 2 3 8 10 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 129967061541120 2 3 9 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                      · exact Or.inr (fast10 74218740477985 0 1 10 11 6 7 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 126462468890880 2 3 10 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                · exact Or.inr (fast10 74321809272865 0 1 10 11 6 7 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                        · exact Or.inr (fast10 3961411551265 0 1 10 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e25 G with r2_9|b2_9
                · rcases e37 G with r4_7|b4_7
                  · rcases e33 G with r3_9|b3_9
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 151067960766720 2 5 4 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10))
                      · exact Or.inr (fast10 663156708385 0 1 5 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 74150904758305 0 1 10 11 5 4 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 74330689503265 0 1 10 11 5 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 113911961503105 0 6 7 3 2 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e44 G with r5_8|b5_8
      · rcases e59 G with r9_11|b9_11
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 123579098433825 0 1 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e8 G with r0_10|b0_10
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 115810303506465 0 1 7 8 9 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
              · rcases e6 G with r0_8|b0_8
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 151141308445185 0 2 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 75907111268865 0 2 3 11 10 5 4 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 r7_8 (r8_0 G r0_8))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 78434701750785 0 2 3 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 126877633120545 0 1 10 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 80635980952065 0 2 3 11 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 151139904664065 0 2 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 78718167233025 0 2 3 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 169476524369680 1 9 8 6 7 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 74320232211745 0 1 10 11 2 3 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                            · exact Or.inr (fast10 74101239027745 0 1 10 11 8 9 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e51 G with r6_11|b6_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 52812334893345 0 1 11 6 7 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 62699341903905 0 1 11 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 60028341994785 0 1 11 3 2 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 727262332705 0 1 5 6 7 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 167126748251425 0 1 7 3 2 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                      · exact Or.inr (fast10 57177194006305 0 1 11 10 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 662837946145 0 1 5 6 7 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e51 G with r6_11|b6_11
              · rcases e6 G with r0_8|b0_8
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 96796550391585 0 1 7 6 11 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 128133202194945 0 2 3 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 97046765766945 0 1 8 9 11 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                        · exact Or.inr (fast10 11285150666785 0 1 8 9 4 5 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 113548634325025 0 1 4 9 8 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 662837946145 0 1 5 6 7 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 169326807377185 0 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e18 G with r1_10|b1_10
          · rcases e40 G with r4_10|b4_10
            · rcases e6 G with r0_8|b0_8
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 108892570801185 0 1 10 2 3 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 129755261536545 0 1 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 141400643687440 1 5 4 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 662837946145 0 1 5 6 7 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 76075044865825 0 1 9 11 10 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 74013460563745 0 1 10 11 9 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 363364517665 0 1 5 8 9 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 371954321185 0 1 5 4 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_214 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (b7_10 : G.blue 7 10) (r4_11 : G.red 4 11) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e3 G with r0_5|b0_5
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 70740000387585 0 2 3 11 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 111548900585985 0 2 3 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 129755266958625 0 1 8 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 127977150489345 0 3 2 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · rcases e21 G with r2_5|b2_5
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 105914708293665 0 1 7 8 9 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 123580228043265 0 2 6 7 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 113610484888065 0 2 3 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 6886846212385 0 1 8 9 4 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 289499621665 0 1 8 9 4 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
    · rcases e12 G with r1_4|b1_4
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 131962874587425 0 1 4 5 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 78434692991265 0 1 4 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e25 G with r2_9|b2_9
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 78434692995105 0 1 4 11 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 10121213550625 0 1 9 8 5 4 6 7 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_0 G b0_3))
            · exact Or.inr (fast10 9159457142305 0 1 5 8 9 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · rcases e29 G with r3_5|b3_5
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 88405613748480 2 3 5 4 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
          · rcases e57 G with r8_11|b8_11
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 87978923165985 0 1 7 8 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e38 G with r4_8|b4_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 91276652742945 0 1 10 8 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 131954285889825 0 1 8 3 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 53356384373025 0 1 11 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 10266988519680 2 3 5 4 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_2 G r2_10))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 111274021589505 0 2 9 8 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                              · exact Or.inr (fast10 129743792448385 0 3 2 6 7 10 11 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11) b1_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 132240334061665 0 5 4 9 8 1 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · rcases e31 G with r3_7|b3_7
                        · rcases e47 G with r5_11|b5_11
                          · rcases e9 G with r0_11|b0_11
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 158773214196225 0 2 3 7 6 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 165506569286145 0 2 3 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 9085846619425 0 1 8 9 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 150994683306240 2 3 7 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                              · exact Or.inr (fast10 186163330811425 0 1 5 4 9 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 167415520429345 0 1 8 9 2 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                        · exact Or.inr (fast10 289787176225 0 1 8 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · rcases e19 G with r1_11|b1_11
                  · rcases e33 G with r3_9|b3_9
                    · rcases e1 G with r0_3|b0_3
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 60491762276385 0 1 11 8 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 53356384250145 0 1 11 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 63187564388385 0 1 11 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 11431461521185 0 1 5 4 8 9 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 363086444065 0 1 4 8 9 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                      · exact Or.inr (fast10 516816446305 0 3 2 6 7 1 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 516279592225 0 1 7 6 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 132304758571105 0 5 4 8 9 1 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 94783362629665 0 1 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e57 G with r8_11|b8_11
          · rcases e27 G with r2_11|b2_11
            · rcases e15 G with r1_7|b1_7
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 141107727989025 0 1 7 6 9 8 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e9 G with r0_11|b0_11
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 163862464722465 0 1 7 6 10 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 166061487969825 0 1 7 6 3 2 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 167148114700065 0 1 7 6 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 113611280255265 0 1 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 158347667461665 0 1 7 8 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 7921624713505 0 1 9 8 6 7 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 132302977919265 0 1 7 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186232051290145 0 1 4 5 3 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 53074638965025 0 1 11 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 52808239057185 0 1 11 4 5 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 59403698211105 0 1 11 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 53218945304865 0 1 11 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 59891439912225 0 1 11 3 2 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 62079462803745 0 1 11 4 5 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 62080866584865 0 1 11 6 7 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 150859238735905 0 1 9 8 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 62079461820705 0 1 11 5 4 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 131943985533985 0 1 4 2 3 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 9022022378785 0 1 9 8 2 3 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 63253593998625 0 1 11 3 2 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 11221011361825 0 1 9 8 4 5 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 225928640545 0 1 9 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e20 G with r2_4|b2_4
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 52808239057185 0 1 11 4 5 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 53210357713185 0 1 11 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e6 G with r0_8|b0_8
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 59414547547425 0 1 11 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 61611313612065 0 1 11 3 2 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 53229794641185 0 1 11 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                        · rcases e10 G with r1_2|b1_2
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 123733719466785 0 1 2 3 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 52817482286625 0 1 11 5 4 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                              · exact Or.inr (fast10 4605658892065 0 1 9 10 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                          · rcases e44 G with r5_8|b5_8
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 53356385356065 0 1 11 3 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 9279719686945 0 1 2 3 4 5 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 9305488114465 0 1 2 3 5 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 9279717463585 0 1 4 5 3 2 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 9459502108705 0 1 4 5 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 61611313612065 0 1 11 3 2 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 53212899985185 0 1 11 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 53147938605345 0 1 11 3 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 95041876099105 0 1 4 5 11 10 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_0 G b0_7))
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 57608396904225 0 1 11 10 8 9 2 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_4 (r4_3 G r3_4) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 6942684850465 0 1 4 5 9 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 167127757833505 0 1 4 3 2 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 9459502108705 0 1 4 5 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 9279717463585 0 1 4 5 3 2 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 4605658888225 0 1 9 10 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 9305486017825 0 1 5 3 2 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · rcases e24 G with r2_8|b2_8
                  · rcases e22 G with r2_6|b2_6
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 88250999251200 2 3 8 9 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 53221243756800 2 3 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 70740124645665 0 1 3 11 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73708198712865 0 1 10 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 53075216113920 2 3 11 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 73699648938240 2 3 10 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 70607272485120 2 3 9 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                                          · exact Or.inr (fast10 57589513080865 0 1 11 10 3 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 9004839695905 0 1 9 5 4 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 9142278518305 0 1 4 5 9 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 149062007416065 0 8 7 6 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 74296609232385 0 8 10 11 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 57757015232545 0 1 11 10 3 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 9142278518305 0 1 4 5 9 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 57901905805345 0 1 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 57837481295905 0 1 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e44 G with r5_8|b5_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 126461022734625 0 1 10 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 10129551663360 2 3 9 4 5 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_2 G r2_10))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167430716731905 0 2 3 9 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 185819734431265 0 1 4 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 123570508630305 0 1 8 5 4 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 186034484035600 1 8 9 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 185970058090000 1 9 8 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 185957173384720 1 9 4 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 185970060186640 1 9 8 2 3 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 131943983437345 0 1 4 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 94783362629665 0 1 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · rcases e21 G with r2_5|b2_5
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 105914707675425 0 1 7 8 9 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
      · rcases e39 G with r4_9|b4_9
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 151068009242880 2 3 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e9 G with r0_11|b0_11
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 158617443862305 0 1 8 9 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e27 G with r2_11|b2_11
                · rcases e47 G with r5_11|b5_11
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 70886561821185 0 2 3 11 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 158764599017985 0 2 6 7 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 158701058261505 0 2 5 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 150859233121825 0 1 9 8 3 2 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 94865241350400 2 3 4 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                      · exact Or.inr (fast10 57901899089680 1 5 11 10 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 131956870561825 0 1 8 3 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 132167317345825 0 1 9 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · rcases e29 G with r3_5|b3_5
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 113630074118400 2 3 5 4 9 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_2 G r2_7))
                · exact Or.inr (fast10 185819699898145 0 1 5 4 6 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186043074629665 0 1 9 8 3 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e27 G with r2_11|b2_11
          · rcases e23 G with r2_7|b2_7
            · rcases e34 G with r3_10|b3_10
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 123580228051200 2 3 6 7 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                · rcases e19 G with r1_11|b1_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 62970126173985 0 1 11 9 8 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 11367037038625 0 1 5 4 9 8 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 186116085080080 1 5 4 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 9168047337505 0 1 5 4 9 8 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 371954317345 0 1 5 4 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 132167317345825 0 1 9 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e37 G with r4_7|b4_7
      · rcases e47 G with r5_11|b5_11
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 63253598511360 2 3 11 5 4 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 r7_8 (r8_9 G) r9_10 (r10_2 G r2_10))
          · exact Or.inr (fast10 9305486021665 0 1 5 2 3 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 93085671393040 1 6 7 10 11 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 225929877025 0 1 9 8 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_215 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (b7_10 : G.blue 7 10) (r4_11 : G.red 4 11) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e6 G with r0_8|b0_8
    · rcases e38 G with r4_8|b4_8
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 94590366654720 2 3 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 131954285766945 0 1 8 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
          · rcases e2 G with r0_4|b0_4
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 74255696228865 0 2 10 11 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e46 G with r5_10|b5_10
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 131980055692065 0 1 2 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · exact Or.inr (fast10 94834902250000 1 2 3 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 131980055692065 0 1 2 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · exact Or.inr (fast10 113593471812385 0 1 2 3 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 94847786156065 0 1 8 9 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132377774129185 0 1 5 4 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 149097192620065 0 1 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
  · rcases e24 G with r2_8|b2_8
    · rcases e16 G with r1_8|b1_8
      · rcases e1 G with r0_3|b0_3
        · rcases e25 G with r2_9|b2_9
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 123433075107105 0 1 8 9 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 148448112317985 0 1 8 7 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
              · exact Or.inr (fast10 76074199324705 0 1 9 11 10 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
          · exact Or.inr (fast10 132356299048225 0 1 5 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 76074198802465 0 1 9 11 10 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
      · rcases e3 G with r0_5|b0_5
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 129764980949505 0 2 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 149097191322640 1 5 3 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 94847787139105 0 1 8 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 132377772831760 1 5 3 2 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))

theorem b910_216 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (r2_10 : G.red 2 10) (b5_6 : G.blue 5 6) (b0_6 : G.blue 0 6) (b7_10 : G.blue 7 10) (b4_11 : G.blue 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e44 G with r5_8|b5_8
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 74320121844225 0 2 10 11 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e10 G with r1_2|b1_2
        · rcases e33 G with r3_9|b3_9
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 7237024319265 0 1 4 5 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
            · rcases e23 G with r2_7|b2_7
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 94588073755425 0 1 2 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                · rcases e57 G with r8_11|b8_11
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 123799294993185 0 1 2 7 6 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 130362005029665 0 1 2 7 6 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 130360851923745 0 1 2 5 4 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 88615744979745 0 1 2 3 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 88607188599585 0 1 2 3 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 74320121452065 0 1 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 53429400913185 0 1 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e32 G with r3_8|b3_8
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 113903338017825 0 1 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                              · rcases e6 G with r0_8|b0_8
                                                · rcases e46 G with r5_10|b5_10
                                                  · exact Or.inl (fast9 95210842374945 0 1 2 3 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e38 G with r4_8|b4_8
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 150658868343585 0 1 2 4 5 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                        · rcases e11 G with r1_3|b1_3
                                                          · exact Or.inl (fast9 71021586953505 0 1 3 11 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                          · rcases e16 G with r1_8|b1_8
                                                            · rcases e47 G with r5_11|b5_11
                                                              · exact Or.inl (fast9 88613772018465 0 1 2 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                              · rcases e48 G with r6_8|b6_8
                                                                · rcases e37 G with r4_7|b4_7
                                                                  · exact Or.inl (fast9 654567605025 0 1 2 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e43 G with r5_7|b5_7
                                                                    · exact Or.inl (fast9 654568588065 0 1 2 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                                    · rcases e58 G with r9_10|b9_10
                                                                      · exact Or.inl (fast9 132585645933345 0 1 2 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                                      · rcases e1 G with r0_3|b0_3
                                                                        · exact Or.inl (fast9 148459845096225 0 1 2 4 5 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                                        · exact Or.inr (fast10 130086850895905 0 1 7 6 9 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                                                · exact Or.inr (fast10 169548221734945 0 1 9 8 6 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                                            · rcases e45 G with r5_9|b5_9
                                                              · exact Or.inl (fast9 88605184181025 0 1 2 3 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                              · exact Or.inr (fast10 11285434888225 0 1 8 9 5 4 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                                      · rcases e9 G with r0_11|b0_11
                                                        · exact Or.inl (fast9 158836486079265 0 1 2 4 5 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                                                        · exact Or.inr (fast10 186253525123105 0 1 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                    · rcases e29 G with r3_5|b3_5
                                                      · exact Or.inl (fast9 123798142870305 0 1 2 4 5 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                      · exact Or.inr (fast10 167127750952225 0 1 5 3 2 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 95221441626145 0 1 5 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 132167317737505 0 1 9 8 3 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 113903606453025 0 1 2 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 167127817676065 0 1 5 4 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 9022015493665 0 1 9 8 3 2 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 132150137869345 0 1 9 2 3 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 131943982454305 0 1 5 4 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 9022015497505 0 1 9 8 2 3 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 131943982584865 0 1 5 2 3 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 94783361646625 0 1 9 8 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
              · rcases e9 G with r0_11|b0_11
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 158701054870305 0 1 2 3 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 167127817672225 0 1 5 4 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                · exact Or.inr (fast10 185819667457825 0 1 6 5 4 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e20 G with r2_4|b2_4
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 149078320349985 0 1 2 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
              · exact Or.inr (fast10 132356299313185 0 1 5 4 3 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 132150137865505 0 1 9 3 2 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · rcases e59 G with r9_11|b9_11
          · rcases e29 G with r3_5|b3_5
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 8349420836385 0 1 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e3 G with r0_5|b0_5
                · rcases e9 G with r0_11|b0_11
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 158911110132225 0 2 3 5 4 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 149079724143105 0 2 3 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 149078319378945 0 2 3 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                        · exact Or.inr (fast10 130469631373840 1 2 3 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 113252006970145 0 1 2 3 4 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
            · exact Or.inr (fast10 131943984677665 0 1 2 3 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 167814947418640 1 2 3 4 5 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
    · exact Or.inr (fast10 132167322959905 0 1 9 8 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
  · rcases e44 G with r5_8|b5_8
    · rcases e28 G with r3_4|b3_4
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 131954284783905 0 1 8 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
        · exact Or.inr (fast10 93085672800385 0 6 7 10 11 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e24 G with r2_8|b2_8
        · rcases e32 G with r3_8|b3_8
          · rcases e25 G with r2_9|b2_9
            · rcases e59 G with r9_11|b9_11
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 131962874587425 0 1 4 5 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e16 G with r1_8|b1_8
                  · rcases e21 G with r2_5|b2_5
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 94570893887265 0 1 8 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 53074900558080 2 3 11 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 131963742611745 0 1 7 6 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 94570893756705 0 1 8 3 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 111544662788385 0 1 8 6 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 113537469929505 0 1 8 9 3 11 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
                                        · rcases e23 G with r2_7|b2_7
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 73693057734945 0 1 10 11 3 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 123571661736225 0 1 8 7 6 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e27 G with r2_11|b2_11
                                                · rcases e46 G with r5_10|b5_10
                                                  · exact Or.inl (fast9 129755262519585 0 1 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 70598683664640 2 3 9 11 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                                                      · rcases e5 G with r0_7|b0_7
                                                        · exact Or.inl (fast9 94573435045665 0 1 8 3 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                        · rcases e6 G with r0_8|b0_8
                                                          · rcases e10 G with r1_2|b1_2
                                                            · rcases e8 G with r0_10|b0_10
                                                              · exact Or.inl (fast9 150658867360545 0 1 2 5 4 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                              · rcases e39 G with r4_9|b4_9
                                                                · exact Or.inl (fast9 88411910652705 0 1 2 3 11 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                                · rcases e31 G with r3_7|b3_7
                                                                  · exact Or.inl (fast9 123735122141985 0 1 2 6 7 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                                  · rcases e20 G with r2_4|b2_4
                                                                    · rcases e29 G with r3_5|b3_5
                                                                      · exact Or.inl (fast9 123733718360865 0 1 2 4 5 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 169532366282785 0 1 9 6 7 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                                    · exact Or.inr (fast10 169326203660065 0 1 5 6 7 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 8386081276705 0 1 2 3 4 5 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 76529747034145 0 1 4 11 10 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 150633976390945 0 1 7 6 2 3 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 113252006839585 0 1 4 3 2 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 106047043045665 0 1 8 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 167127506175265 0 1 4 3 2 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 94573435045665 0 1 8 3 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 131954285766945 0 1 8 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 111739002130465 0 1 6 7 10 11 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 76555225372705 0 1 4 11 10 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                                      · exact Or.inr (fast10 130430976366625 0 1 4 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 130469634506785 0 1 5 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149161618112545 0 1 4 5 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 95285866135585 0 1 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 131943982584865 0 1 5 2 3 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 93085672800385 0 6 7 10 11 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e11 G with r1_3|b1_3
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 75894085400865 0 1 3 11 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · exact Or.inr (fast10 167814944212240 1 5 4 3 2 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                · exact Or.inr (fast10 167814947418145 0 1 3 4 5 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
            · exact Or.inr (fast10 111738993740065 0 1 6 7 10 11 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 111777648443425 0 1 6 7 10 11 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 93085665490945 0 6 7 10 11 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 111777656799265 0 1 6 7 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_217 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (b2_10 : G.blue 2 10) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 130041023312385 0 2 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
  · rcases e41 G with r4_11|b4_11
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 123443275641345 0 2 3 9 8 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
      · rcases e31 G with r3_7|b3_7
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 70876892727585 0 1 4 11 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 109214307485985 0 1 10 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 113903124418560 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                · rcases e53 G with r7_9|b7_9
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 111549695953185 0 1 7 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 130039540097280 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 165507722392065 0 2 3 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e38 G with r4_8|b4_8
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 158910574375425 0 2 3 7 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 167569273147905 0 2 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 165506570269185 0 2 3 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 158774209032705 0 2 3 4 5 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 53212229175585 0 1 11 4 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 167432152953345 0 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e30 G with r3_6|b3_6
                                                · exact Or.inl (fast9 158773465854465 0 2 3 6 7 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 57827567625505 0 1 11 10 2 3 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 94781515040545 0 1 9 8 11 10 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 53212229175585 0 1 11 4 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 57177197208865 0 1 11 10 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 167569558352385 0 2 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 57678726465825 0 1 11 10 8 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 185967928702480 1 9 8 4 5 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 113271343716385 0 1 5 4 8 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 7920065009185 0 1 9 8 3 2 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 76375409233920 3 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6))
                            · exact Or.inr (fast10 185818910259265 0 5 4 1 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185818344159265 0 1 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e24 G with r2_8|b2_8
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 96797409419520 2 3 5 4 11 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 88405613748480 2 3 5 4 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 123163293157665 0 1 7 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 105567884773665 0 1 8 5 4 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167568153465345 0 2 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 186253272350785 0 5 4 1 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 7985798121505 0 1 8 9 7 6 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 106068516878625 0 1 3 5 4 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · exact Or.inr (fast10 6087958869025 0 1 3 2 10 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                          · exact Or.inr (fast10 7920065009185 0 1 9 8 3 2 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 3734350922785 0 1 10 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e19 G with r1_11|b1_11
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 53284773595425 0 1 11 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 113457024243745 0 1 9 7 6 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 185955783112720 1 9 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 94781515532065 0 1 9 8 11 10 2 3 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_6 (b6_0 G b0_6))
            · rcases e29 G with r3_5|b3_5
              · rcases e23 G with r2_7|b2_7
                · rcases e30 G with r3_6|b3_6
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 87974896634145 0 1 8 7 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 129764980957440 2 3 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                        · exact Or.inr (fast10 94845939549985 0 1 8 9 11 10 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 94847787139105 0 1 8 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 76072606070305 0 1 9 11 10 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 76074485089825 0 1 9 11 10 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 76072637527585 0 1 9 11 10 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e19 G with r1_11|b1_11
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 53283369814305 0 1 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 58780922710305 0 1 11 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 7323766965520 1 6 7 3 2 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 57176629011745 0 1 11 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e44 G with r5_8|b5_8
      · rcases e31 G with r3_7|b3_7
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 123168392186145 0 1 4 5 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 94589147492865 0 2 3 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
            · rcases e30 G with r3_6|b3_6
              · rcases e53 G with r7_9|b7_9
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3661040224545 0 1 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 148659829612800 2 3 9 8 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57197807569185 0 1 11 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 94589197820160 2 3 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e43 G with r5_7|b5_7
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 495368309025 0 1 8 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 148668419416320 2 3 9 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 148805919977985 0 2 3 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 57610938097920 2 3 11 10 8 9 6 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) r5_7 (r7_2 G r2_7))
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 167569309962240 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                          · exact Or.inr (fast10 57177448867105 0 1 11 10 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 6612798883105 0 1 8 3 2 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 132256622457345 0 2 3 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · exact Or.inr (fast10 130404640424065 0 6 7 5 4 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 92374126586145 0 1 8 10 11 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 113285476135425 0 2 3 6 7 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 76100654342400 2 3 9 11 10 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_2 G r2_7))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 507616987425 0 1 7 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 113594178537505 0 1 7 6 9 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 130040872319265 0 1 3 9 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 93022415364880 1 3 2 10 11 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 76519305344545 0 1 4 11 10 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e48 G with r6_8|b6_8
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 167487390289920 3 6 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 53284521937185 0 1 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 167431554600960 3 6 7 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11))
                              · exact Or.inr (fast10 113475619981345 0 1 9 8 4 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 167350800877345 0 1 9 8 6 7 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 113458444306465 0 1 9 5 4 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e24 G with r2_8|b2_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 73703618533665 0 1 10 11 3 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e25 G with r2_9|b2_9
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 111276026008065 0 2 9 8 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                          · exact Or.inr (fast10 132148711827745 0 1 9 7 6 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 95110342903585 0 1 5 4 11 10 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 148657576433185 0 1 9 8 3 2 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 76448706790945 0 1 4 11 10 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · rcases e43 G with r5_7|b5_7
                · rcases e48 G with r6_8|b6_8
                  · rcases e45 G with r5_9|b5_9
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 76373922750720 2 3 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 76375532777985 0 2 3 11 10 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 94560838780705 0 1 5 4 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 113456028424225 0 1 9 5 4 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 167349190289185 0 1 9 8 6 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                · exact Or.inr (fast10 167126928877345 0 1 5 7 6 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
        · exact Or.inr (fast10 94560587122465 0 1 5 4 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e30 G with r3_6|b3_6
        · rcases e23 G with r2_7|b2_7
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3661577087265 0 1 10 8 9 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903941988865 0 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 130040872319265 0 1 3 9 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                · exact Or.inr (fast10 111776532739105 0 1 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 111777371587600 1 6 7 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
        · exact Or.inr (fast10 111776566293520 1 6 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))

theorem b910_218 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (b2_10 : G.blue 2 10) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · rcases e2 G with r0_4|b0_4
    · rcases e1 G with r0_3|b0_3
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 298089787905 0 2 3 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
        · rcases e24 G with r2_8|b2_8
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 70400512438785 0 2 3 11 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 57206372900865 0 3 11 10 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
              · rcases e28 G with r3_4|b3_4
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73697352832545 0 1 10 11 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57196086266145 0 1 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 76373117448705 0 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e11 G with r1_3|b1_3
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 31768261665 0 1 3 2 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 75892079999265 0 1 3 11 10 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 111070407716865 0 4 5 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 148643068053025 0 1 9 5 4 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 95246328792865 0 1 6 7 11 10 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 169464497988880 1 9 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 93047909524240 1 3 2 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_1 G b1_9))
                        · exact Or.inr (fast10 95283918898960 1 5 4 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                · rcases e5 G with r0_7|b0_7
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 306646168065 0 2 3 9 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 130431867634960 1 5 4 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_1 G b1_9))
                  · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 113976958715920 1 5 4 6 7 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 131943093283105 0 1 5 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
    · rcases e29 G with r3_5|b3_5
      · rcases e24 G with r2_8|b2_8
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 113284061813025 0 1 4 5 3 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e1 G with r0_3|b0_3
            · rcases e15 G with r1_7|b1_7
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 88477198739745 0 1 7 6 11 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 516273760545 0 1 7 6 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 5524207733025 0 1 7 6 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 580631423265 0 1 7 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 370246977825 0 1 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 361590461985 0 1 7 8 9 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                · exact Or.inr (fast10 113457275471905 0 1 9 6 7 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 113251110787105 0 1 5 6 7 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                        · exact Or.inr (fast10 7920064026145 0 1 9 8 3 2 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111258856195105 0 1 9 2 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
              · rcases e25 G with r2_9|b2_9
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 111274021589505 0 2 9 8 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 53358073235745 0 1 11 3 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74247105960225 0 1 10 11 3 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 225357238785 0 2 9 8 5 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 224791130625 0 2 9 8 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 7176894888225 0 1 3 5 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 27788589345 0 1 3 4 5 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 151139904663585 0 1 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 94865244426240 3 4 5 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6))
                                            · rcases e48 G with r6_8|b6_8
                                              · rcases e16 G with r1_8|b1_8
                                                · rcases e54 G with r7_10|b7_10
                                                  · exact Or.inl (fast9 7178299652385 0 1 3 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · rcases e50 G with r6_10|b6_10
                                                      · exact Or.inl (fast9 111630562113825 0 1 3 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                      · rcases e6 G with r0_8|b0_8
                                                        · rcases e46 G with r5_10|b5_10
                                                          · exact Or.inl (fast9 113631958152225 0 1 3 2 9 11 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_0 G r0_8))
                                                          · rcases e34 G with r3_10|b3_10
                                                            · rcases e31 G with r3_7|b3_7
                                                              · rcases e38 G with r4_8|b4_8
                                                                · rcases e42 G with r5_6|b5_6
                                                                  · exact Or.inl (fast9 36344969505 0 1 3 4 5 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                                                  · rcases e43 G with r5_7|b5_7
                                                                    · exact Or.inl (fast9 36093311265 0 1 3 4 5 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                                                    · rcases e5 G with r0_7|b0_7
                                                                      · exact Or.inl (fast9 105929328571425 0 1 3 2 9 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_11 (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                                      · exact Or.inr (fast10 113458695964705 0 1 9 5 4 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 169623411884065 0 1 5 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 169327025485345 0 1 5 4 6 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 98957777999905 0 1 5 4 11 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                                                        · exact Or.inr (fast10 111712158549025 0 1 6 2 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 130396627075105 0 1 4 6 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 169696427180065 0 1 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 76074736748065 0 1 9 11 10 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 111052698760225 0 1 3 2 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 7723770458625 0 2 3 6 7 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 508225401345 0 2 3 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e54 G with r7_10|b7_10
                                          · exact Or.inl (fast9 76447884521985 0 2 3 11 10 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 94590367445505 0 2 3 5 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 75894094836225 0 2 3 11 10 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 113251110787105 0 1 5 6 7 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                                        · exact Or.inr (fast10 148436656870945 0 1 5 4 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 113457266071585 0 1 9 6 7 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                                · exact Or.inr (fast10 94559135172385 0 1 6 7 11 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 95284973700880 1 4 6 7 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e43 G with r5_7|b5_7
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 75894346494465 0 2 3 11 10 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                          · exact Or.inr (fast10 167349190289185 0 1 9 8 6 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · exact Or.inr (fast10 167126928877345 0 1 5 7 6 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 148434953262625 0 1 7 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · rcases e42 G with r5_6|b5_6
                  · rcases e16 G with r1_8|b1_8
                    · rcases e38 G with r4_8|b4_8
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 148448653381665 0 1 8 5 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 123159351167265 0 1 8 7 6 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 14870153505 0 1 8 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 75868604626465 0 1 5 11 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                      · exact Or.inr (fast10 95147535238945 0 1 6 7 11 10 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · exact Or.inr (fast10 130032434021665 0 1 8 9 2 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 111258856195105 0 1 9 2 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 131943093283105 0 1 5 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 129968009512225 0 1 9 8 2 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · exact Or.inr (fast10 129744674374945 0 1 5 3 2 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
  · rcases e2 G with r0_4|b0_4
    · rcases e29 G with r3_5|b3_5
      · rcases e8 G with r0_10|b0_10
        · rcases e20 G with r2_4|b2_4
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 444684521985 0 2 4 5 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 111274021712385 0 2 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 148797433841185 0 1 5 8 9 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 76592999499280 1 6 7 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
        · exact Or.inr (fast10 169550399537185 0 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 76592999069200 1 6 7 11 10 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_1 G b1_9))
    · rcases e29 G with r3_5|b3_5
      · rcases e20 G with r2_4|b2_4
        · rcases e8 G with r0_10|b0_10
          · rcases e58 G with r9_10|b9_10
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 10477123940865 0 2 3 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
              · rcases e11 G with r1_3|b1_3
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 10475429770785 0 1 3 5 4 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 94593493894945 0 1 6 7 11 10 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 111052697777185 0 1 3 2 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 130105451610145 0 1 5 8 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
          · exact Or.inr (fast10 169550399537185 0 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 76592999499280 1 6 7 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 129744674374945 0 1 5 3 2 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_219 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) (b2_10 : G.blue 2 10) (b3_9 : G.blue 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e44 G with r5_8|b5_8
    · rcases e41 G with r4_11|b4_11
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 70401114059265 0 2 3 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · rcases e54 G with r7_10|b7_10
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 123168392186145 0 1 4 5 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e51 G with r6_11|b6_11
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 78719855112705 0 2 3 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e31 G with r3_7|b3_7
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 105567884773665 0 1 8 5 4 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 88614645408000 2 3 7 6 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 113250864280065 0 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e23 G with r2_7|b2_7
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 167569306694145 0 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 108853920598305 0 1 10 5 4 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 158774208049665 0 2 3 5 4 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 52804212525345 0 1 11 4 5 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 158765483569665 0 2 3 5 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 57657940141345 0 1 11 10 2 3 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 52804212525345 0 1 11 4 5 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 57861958296865 0 1 11 10 2 3 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 95176647477025 0 1 4 5 11 10 2 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_0 G b0_6))
                              · exact Or.inr (fast10 436378695745 0 4 5 1 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 186251260098625 0 4 5 1 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 7984520975905 0 1 8 9 3 2 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e24 G with r2_8|b2_8
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 87996170111265 0 1 7 6 11 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e47 G with r5_11|b5_11
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 111090462040320 2 3 6 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 111091598434560 2 3 4 5 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_2 G r2_8))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 70400512438785 0 2 3 11 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 59889029482785 0 1 11 4 5 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 94560586991425 0 4 5 1 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 149159986550305 0 1 4 6 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 94560588105505 0 1 4 5 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 8384655235105 0 1 7 6 4 5 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 727547410465 0 1 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 10584497354785 0 1 5 4 6 7 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_0 G b0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 129756603386145 0 1 8 5 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 113938053371920 1 4 5 7 6 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_1 G b1_9))
                · exact Or.inr (fast10 95219494389520 1 5 4 6 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
          · rcases e16 G with r1_8|b1_8
            · rcases e3 G with r0_5|b0_5
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 70876902470145 0 2 3 11 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 9142277531425 0 1 5 4 9 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 6805252556065 0 1 9 3 2 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 7259906344720 1 5 4 6 7 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
      · rcases e5 G with r0_7|b0_7
        · rcases e53 G with r7_9|b7_9
          · rcases e48 G with r6_8|b6_8
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 123168392186145 0 1 4 5 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e43 G with r5_7|b5_7
                · rcases e6 G with r0_8|b0_8
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 131980590343425 0 7 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 131981666169345 0 2 3 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 70400260780545 0 2 3 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 75902399558145 0 2 3 11 10 7 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_0 G r0_5))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 129756603386145 0 1 8 5 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 148721843656225 0 1 8 9 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 76512812347905 0 2 3 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 8385474107425 0 1 5 4 6 7 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 95219428394785 0 1 5 4 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 113937735850000 1 6 7 5 4 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_1 G b1_9))
            · exact Or.inr (fast10 76454882932240 1 5 4 11 10 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_1 G b1_6))
          · exact Or.inr (fast10 76418644145680 1 5 4 11 10 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 129951366399265 0 1 9 3 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e2 G with r0_4|b0_4
      · rcases e19 G with r1_11|b1_11
        · rcases e54 G with r7_10|b7_10
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 58782005133345 0 1 11 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · rcases e51 G with r6_11|b6_11
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 59954858360865 0 1 11 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                · rcases e31 G with r3_7|b3_7
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 57197816512545 0 1 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 63116691916065 0 1 11 3 2 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 52777976424225 0 1 11 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 63189001715745 0 1 11 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 59671859726625 0 1 11 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 113903690330145 0 1 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 150634825592865 0 1 3 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 167813018052385 0 1 6 4 5 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 167814092883745 0 1 6 7 4 5 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 92801535124240 1 3 2 10 11 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_1 G b1_6))
                          · exact Or.inr (fast10 186324327073825 0 1 6 4 5 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 11501978290465 0 1 6 4 5 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e59 G with r9_11|b9_11
                      · rcases e8 G with r0_10|b0_10
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 53074647908385 0 1 11 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 126878702668065 0 1 10 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 11147424401680 1 9 8 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_1 G b1_10))
                        · exact Or.inr (fast10 11501978290465 0 1 6 4 5 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 167814373795600 1 5 4 6 7 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                    · exact Or.inr (fast10 130430414701840 1 6 7 3 2 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_1 G b1_9))
              · rcases e32 G with r3_8|b3_8
                · rcases e37 G with r4_7|b4_7
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 111069743297025 0 2 3 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 76454773683745 0 1 6 11 10 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113938052388880 1 5 4 7 6 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_1 G b1_9))
                · exact Or.inr (fast10 95283918898960 1 5 4 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
          · rcases e7 G with r0_9|b0_9
            · rcases e28 G with r3_4|b3_4
              · rcases e27 G with r2_11|b2_11
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 52777722546465 0 1 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 106207832655105 0 5 4 3 2 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 6087103247905 0 1 6 7 10 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                · exact Or.inr (fast10 130430978463760 1 5 4 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_1 G b1_9))
              · exact Or.inr (fast10 5124743718160 1 6 7 10 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 8385474107425 0 1 5 4 6 7 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 186251294767120 1 6 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e19 G with r1_11|b1_11
        · rcases e50 G with r6_10|b6_10
          · rcases e23 G with r2_7|b2_7
            · rcases e41 G with r4_11|b4_11
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 78719603454465 0 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e31 G with r3_7|b3_7
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 58293275887905 0 1 11 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 129982900356385 0 1 9 3 2 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 59672245569825 0 1 11 9 8 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · exact Or.inr (fast10 76074759910945 0 1 9 11 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
              · exact Or.inr (fast10 167486548502305 0 1 5 8 9 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
            · exact Or.inr (fast10 363079558945 0 1 5 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
          · exact Or.inr (fast10 4913503036705 0 1 6 10 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 57690010838305 0 1 11 10 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 113938304047120 1 5 4 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_1 G b1_9))

theorem b910_220 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (r0_11 : G.red 0 11) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 158763470522145 0 1 4 5 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 10411005138465 0 1 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
    · rcases e45 G with r5_9|b5_9
      · exact Or.inl (fast9 150976694810145 0 1 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e1 G with r0_3|b0_3
        · rcases e26 G with r2_10|b2_10
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 95137824966945 0 1 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 165223097141025 0 1 4 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e22 G with r2_6|b2_6
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 158331121665825 0 1 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 150633181312545 0 1 4 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 150634250860065 0 1 4 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 167569021469985 0 1 7 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 150993870485025 0 1 4 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 57610946488065 0 3 11 10 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 163161512838945 0 1 4 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 129968554442785 0 1 9 8 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 57610946488065 0 3 11 10 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 80779745121825 0 1 4 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 132305011474465 0 1 5 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 162729163982625 0 1 4 10 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 76384285622305 0 1 5 11 10 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 129967229304865 0 1 9 8 7 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e54 G with r7_10|b7_10
                  · rcases e5 G with r0_7|b0_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 148659102585345 0 2 9 8 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 163161512838945 0 1 4 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 76384285630720 2 3 5 11 10 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 167568149267745 0 1 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 363616172065 0 1 5 8 9 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 167568149267745 0 1 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 132240338264320 2 3 4 9 8 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
          · rcases e51 G with r6_11|b6_11
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 80779745121825 0 1 4 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 169622875152640 2 3 5 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10))
            · exact Or.inr (fast10 111778790913040 1 5 3 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
        · rcases e23 G with r2_7|b2_7
          · rcases e51 G with r6_11|b6_11
            · rcases e20 G with r2_4|b2_4
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 150634439603745 0 1 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 167569491428385 0 1 4 2 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e24 G with r2_8|b2_8
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 158331373324065 0 1 4 5 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 167402373580065 0 1 4 9 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 163853874792225 0 1 7 6 10 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 133041045595425 0 1 4 5 2 3 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_6 G r6_11) r6_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 443262806305 0 1 7 6 4 9 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 517094025505 0 1 5 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 63188968146465 0 1 11 6 7 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 57756129206305 0 1 11 10 6 7 8 9 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_0 G b0_3))
              · exact Or.inr (fast10 298084509985 0 1 5 9 8 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 163161512838945 0 1 4 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e53 G with r7_9|b7_9
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 160817903339265 0 10 8 9 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 129948669290785 0 1 9 5 4 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 113457023721505 0 1 9 7 6 11 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
          · exact Or.inr (fast10 225608902945 0 1 9 8 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))

theorem b910_221 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (_b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (r0_11 : G.red 0 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 10412124821025 0 1 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
  · rcases e15 G with r1_7|b1_7
    · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 111276311212545 0 2 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e47 G with r5_11|b5_11
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 160816469337345 0 10 8 9 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 160818473755905 0 10 8 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
            · rcases e45 G with r5_9|b5_9
              · rcases e26 G with r2_10|b2_10
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 158837646569985 0 2 3 7 6 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 76373117448705 0 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e24 G with r2_8|b2_8
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 151046574846465 0 2 3 7 6 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 10412164657665 0 2 3 7 6 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 160898069268225 0 10 4 5 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 164334047085345 0 1 2 3 10 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 111778789077520 1 2 3 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 126804620773665 0 1 10 8 9 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 73699039025185 0 1 10 11 6 7 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 132166177165345 0 1 9 8 7 6 11 10 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_0 G b0_4))
                · exact Or.inr (fast10 111778788946960 1 4 3 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
              · rcases e26 G with r2_10|b2_10
                · rcases e40 G with r4_10|b4_10
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 165223105757985 0 1 2 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 517986403105 0 1 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 167487524503585 0 1 7 8 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                · exact Or.inr (fast10 167332098172705 0 1 9 5 4 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
        · rcases e58 G with r9_10|b9_10
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 167633731203585 0 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e54 G with r7_10|b7_10
              · rcases e32 G with r3_8|b3_8
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 165289534697985 0 2 3 8 9 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 150634791924225 0 2 4 5 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 167632575878145 0 5 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 167423999238945 0 1 2 9 8 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 151002464612865 0 2 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e26 G with r2_10|b2_10
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 167413530715425 0 1 8 9 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 167632579080705 0 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 167349113475585 0 2 9 8 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e33 G with r3_9|b3_9
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 167632577974785 0 2 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                              · exact Or.inr (fast10 111778793009680 1 2 3 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                                            · exact Or.inr (fast10 167495309738785 0 1 2 3 9 8 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 92876962988065 0 1 4 10 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 517986403105 0 1 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 92876962792225 0 1 2 10 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 111639260054305 0 1 2 3 10 11 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 10412158367265 0 1 3 7 6 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 111631568746785 0 1 3 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 7178299652385 0 1 3 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · exact Or.inr (fast10 88184443082785 0 1 9 8 11 5 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 129779315725345 0 1 4 2 3 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 106281236177680 1 3 2 4 5 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                · rcases e26 G with r2_10|b2_10
                  · rcases e20 G with r2_4|b2_4
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 150634791924225 0 2 4 5 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 167569306694145 0 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 167415409304865 0 1 8 9 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 161645394822945 0 1 10 8 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 161988993288225 0 1 10 8 9 5 4 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_0 G r0_11))
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 161629625321505 0 1 10 6 7 5 4 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_0 G r0_11))
                                        · rcases e23 G with r2_7|b2_7
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 3299954157345 0 1 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 162179374409505 0 1 10 6 7 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_0 G r0_11))
                                              · rcases e40 G with r4_10|b4_10
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e46 G with r5_10|b5_10
                                                    · rcases e10 G with r1_2|b1_2
                                                      · rcases e6 G with r0_8|b0_8
                                                        · exact Or.inl (fast9 8286434771745 0 1 2 3 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                        · rcases e29 G with r3_5|b3_5
                                                          · exact Or.inl (fast9 9897623446305 0 1 2 4 5 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                                          · rcases e24 G with r2_8|b2_8
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                              · rcases e21 G with r2_5|b2_5
                                                                · rcases e7 G with r0_9|b0_9
                                                                  · exact Or.inl (fast9 8350859281185 0 1 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e38 G with r4_8|b4_8
                                                                    · exact Or.inl (fast9 167632578085665 0 1 2 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                                                    · rcases e39 G with r4_9|b4_9
                                                                      · exact Or.inl (fast9 167568153576225 0 1 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · rcases e11 G with r1_3|b1_3
                                                                        · exact Or.inl (fast9 167126848910625 0 1 3 7 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                                        · rcases e55 G with r7_11|b7_11
                                                                          · exact Or.inl (fast9 164929014596385 0 1 2 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                          · exact Or.inr (fast10 141400897564705 0 1 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 582408693025 0 1 4 5 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                            · rcases e28 G with r3_4|b3_4
                                                              · exact Or.inl (fast9 167127495758625 0 1 2 4 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                              · exact Or.inr (fast10 509398435105 0 1 4 3 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 123579270775585 0 1 2 3 8 9 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                    · exact Or.inr (fast10 111568658563105 0 1 4 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 88403484051745 0 1 4 5 11 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
                                                · exact Or.inr (fast10 92876962988065 0 1 4 10 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 654349399585 0 1 4 5 7 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 73668898674465 0 1 10 11 3 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_2 G r2_7) r2_5 (r5_4 G) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 371955300385 0 1 4 5 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 150856606438945 0 1 9 8 3 2 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 148795763064865 0 1 7 8 9 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 167632579080705 0 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 167568154571265 0 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 167127465227265 0 4 5 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 73704227763745 0 1 10 11 5 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 74111965069345 0 1 10 11 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 73704228155425 0 1 10 11 5 4 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 169475224061200 1 9 8 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 94594947837985 0 1 4 5 11 10 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 87997878072865 0 1 4 5 11 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 160818473755905 0 10 8 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 158553189340705 0 1 9 8 3 2 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_0 G b0_6))
                  · exact Or.inr (fast10 94596826892065 0 1 4 5 11 10 2 3 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 129967229304865 0 1 9 8 7 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 95075984146465 0 1 4 5 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))

theorem b910_222 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (r0_11 : G.red 0 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 160816469337345 0 10 8 9 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
  · rcases e50 G with r6_10|b6_10
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 80266367742465 0 2 3 11 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_0 G r0_10))
      · rcases e57 G with r8_11|b8_11
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 128669502703905 0 1 7 6 10 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 163161562973985 0 1 6 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
            · rcases e3 G with r0_5|b0_5
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 80779750552065 0 2 3 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 94783612649985 0 2 9 8 11 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 165223105766145 0 3 2 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 80700153803265 0 2 3 11 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 62015183799585 0 1 11 3 2 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 132164891247105 0 2 9 8 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 57610694829825 0 3 11 10 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 132310915625985 0 5 3 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 185968870581520 1 9 8 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 186115430774800 1 5 4 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 80700153803265 0 2 3 11 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 57690084644385 0 1 11 10 6 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 63188716488225 0 1 11 7 6 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 148659992154145 0 1 9 8 3 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 167413649790465 0 5 8 9 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 57757015539745 0 1 11 10 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 57692584763425 0 1 11 10 4 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 582407706145 0 1 5 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 371417450785 0 1 5 4 9 8 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_0 G b0_6))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 163161514936065 0 5 4 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e55 G with r7_11|b7_11
                          · rcases e22 G with r2_6|b2_6
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 63188716488225 0 1 11 7 6 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 165225361846785 0 2 3 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 57829325381665 0 1 11 10 4 5 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                            · exact Or.inr (fast10 371383904545 0 1 5 4 9 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e24 G with r2_8|b2_8
                              · rcases e20 G with r2_4|b2_4
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 151002462516225 0 5 4 2 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 95147535081505 0 1 6 7 11 10 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                · exact Or.inr (fast10 113474378705185 0 1 9 8 7 11 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 111086916643105 0 1 5 4 10 11 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 132239358929185 0 1 4 9 8 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 148435230959905 0 1 5 7 6 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · rcases e22 G with r2_6|b2_6
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 80700153803265 0 2 3 11 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 160530144921345 0 10 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 167413536982305 0 1 8 9 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 128197880643840 2 5 4 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 165223105769985 0 2 3 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 162143610865185 0 1 10 4 5 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 74175438487585 0 1 10 11 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 94559135172385 0 1 6 7 11 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 224792119585 0 1 9 8 7 6 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e19 G with r1_11|b1_11
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 63188716488225 0 1 11 7 6 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 63114678650145 0 1 11 3 2 9 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 132303844605985 0 1 6 8 9 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e33 G with r3_9|b3_9
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 113548600553985 0 2 3 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 158628015256065 0 2 3 9 8 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 167495252063265 0 1 3 2 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 160816469333505 0 10 8 9 3 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 132237905375745 0 2 3 9 8 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 590401057825 0 1 3 2 4 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 517982082145 0 5 4 2 3 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 92877210452065 0 5 4 10 11 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 9020784600865 0 1 9 8 7 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e10 G with r1_2|b1_2
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 116028547007265 0 1 2 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 434926876705 0 1 6 7 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 57520226394145 0 1 11 10 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 371391546145 0 1 2 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 9140825581345 0 1 6 7 9 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 370502371105 0 1 6 7 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 131942530504225 0 1 6 7 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 224825796385 0 1 9 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e4 G with r0_6|b0_6
          · rcases e26 G with r2_10|b2_10
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
              · rcases e1 G with r0_3|b0_3
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 111276318523905 0 2 9 8 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 144396808261665 0 1 10 8 9 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 161997585318945 0 1 10 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 126443913307425 0 1 10 6 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 163162351503105 0 6 7 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 130038884213505 0 3 2 9 8 10 11 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 130396620193825 0 1 5 6 7 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 163162351503105 0 6 7 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 149161613866000 1 4 3 2 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e3 G with r0_5|b0_5
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 132216430854945 0 1 2 9 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 97890901377825 0 1 2 3 11 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 57610694829825 0 3 11 10 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 169841799677200 1 5 4 3 2 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 74102960914465 0 1 10 11 8 9 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169841802883600 1 2 3 4 5 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e40 G with r4_10|b4_10
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 78067629699585 0 2 3 11 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 94783352184865 0 1 9 8 11 10 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_0 G b0_3))
                  · exact Or.inr (fast10 111632914358305 0 1 5 4 10 11 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_0 G b0_3))
            · exact Or.inr (fast10 149161043449360 1 4 6 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
          · rcases e26 G with r2_10|b2_10
            · rcases e40 G with r4_10|b4_10
              · rcases e21 G with r2_5|b2_5
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 167413536982305 0 1 8 9 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 78718166249985 0 2 3 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167126898246945 0 1 6 7 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 115449534108705 0 1 7 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e18 G with r1_10|b1_10
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 161997585318945 0 1 10 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 162040535008545 0 1 10 3 2 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 162040531683105 0 1 10 4 5 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 164927910642465 0 1 2 7 6 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 517986403105 0 1 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 141464747337505 0 1 4 6 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 149160763588705 0 6 7 4 5 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149161328730145 0 1 4 6 7 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 149161049915425 0 1 6 7 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 726696088705 0 6 7 2 3 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 224857253665 0 1 9 8 7 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 94783922470945 0 1 9 8 11 10 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 129779315721505 0 1 4 3 2 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · rcases e3 G with r0_5|b0_5
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 80779747218945 0 5 4 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
        · rcases e10 G with r1_2|b1_2
          · rcases e32 G with r3_8|b3_8
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 158763474961185 0 1 2 3 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e7 G with r0_9|b0_9
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 150654575592225 0 1 2 3 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 106205956829985 0 1 2 4 5 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e57 G with r8_11|b8_11
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 164948227867425 0 1 2 3 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 87963235468065 0 1 2 3 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 113273470993185 0 1 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 57198380082945 0 5 11 10 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 148730431955745 0 1 2 9 8 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 7325186479120 1 5 4 2 3 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 94560268364065 0 1 5 4 11 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 149161362211600 1 4 2 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 151066892059425 0 1 2 3 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 298940008225 0 1 5 9 8 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 95286117793825 0 1 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 76594133827600 1 5 4 11 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 95286114660880 1 2 3 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
      · rcases e22 G with r2_6|b2_6
        · rcases e55 G with r7_11|b7_11
          · rcases e34 G with r3_10|b3_10
            · rcases e59 G with r9_11|b9_11
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 167569021469985 0 1 7 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 150922835526945 0 1 8 9 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 165506615104545 0 1 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 163161520484865 0 2 3 10 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 63188716488225 0 1 11 7 6 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 186034231271440 1 8 9 5 4 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 148658861965345 0 1 9 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 76074451566625 0 1 9 11 10 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 7921373642785 0 1 9 8 7 6 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_3 G b3_10) b3_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 113474523430945 0 1 9 8 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 224825796385 0 1 9 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_223 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (r0_11 : G.red 0 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e26 G with r2_10|b2_10
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 76375406948865 0 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
      · rcases e50 G with r6_10|b6_10
        · rcases e1 G with r0_3|b0_3
          · rcases e43 G with r5_7|b5_7
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 167333659410945 0 2 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 10120962834945 0 2 9 8 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 75894377951745 0 2 3 11 10 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 148435517018625 0 2 4 5 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 3780986837025 0 1 10 6 7 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 3300841116705 0 1 10 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 6895696880385 0 3 2 9 8 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 163161562973985 0 1 6 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 653970069025 0 1 6 7 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169476197144080 1 9 8 7 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
            · rcases e37 G with r4_7|b4_7
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 167333658427905 0 2 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 10120961851905 0 2 9 8 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 148435516035585 0 2 5 4 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 8836480315905 0 2 3 5 4 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 6895688033025 0 3 2 9 8 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                          · exact Or.inr (fast10 225642706465 0 1 9 8 5 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                      · exact Or.inr (fast10 662842861345 0 1 4 6 7 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 165225361842945 0 3 2 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e10 G with r1_2|b1_2
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 6005236733985 0 1 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 132237899096865 0 1 2 9 8 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 94558126424865 0 1 2 3 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 57608405329665 0 3 11 10 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 62015183799585 0 1 11 3 2 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                              · exact Or.inr (fast10 176074741204240 1 9 8 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_1 G b1_11))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 57610694829825 0 3 11 10 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 140962715817505 0 1 9 8 3 2 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e58 G with r9_10|b9_10
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 164343501030945 0 1 7 6 10 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 165443297878785 0 3 2 7 6 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 78501415760385 0 2 3 11 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 76308693922305 0 2 3 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 111777605497360 1 2 3 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 4767573553665 0 2 3 10 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 9303054692865 0 2 3 5 4 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 132229309293825 0 4 8 9 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 113252002054945 0 1 2 3 5 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 167351096246305 0 1 9 8 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                          · exact Or.inr (fast10 93048728400400 1 2 3 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_1 G b1_9))
                      · exact Or.inr (fast10 151321453146640 1 2 3 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                    · exact Or.inr (fast10 141464503202320 1 2 3 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
          · rcases e57 G with r8_11|b8_11
            · rcases e58 G with r9_10|b9_10
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 164343501030945 0 1 7 6 10 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                · rcases e21 G with r2_5|b2_5
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 150633937401345 0 6 7 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 167568992109825 0 6 7 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 132310916923905 0 2 5 4 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 109148154918945 0 1 10 9 8 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 74185096732705 0 1 10 11 5 4 9 8 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_0 G b0_3))
                        · exact Or.inr (fast10 224821487905 0 1 9 8 7 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 224790030625 0 1 9 8 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 95075816415265 0 1 4 5 11 10 9 8 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_0 G b0_3))
            · exact Or.inr (fast10 88186825449505 0 1 9 8 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
        · rcases e2 G with r0_4|b0_4
          · rcases e32 G with r3_8|b3_8
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 76373117448705 0 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e10 G with r1_2|b1_2
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 129766145409825 0 1 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 151002463499265 0 4 5 2 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 88403320849185 0 1 2 3 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 130313753740065 0 1 2 3 8 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 88405862007585 0 1 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 109212429023265 0 1 10 8 9 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                                  · exact Or.inr (fast10 169476532234000 1 9 8 6 7 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 148795763073280 2 3 7 8 9 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                          · exact Or.inr (fast10 167351913152545 0 1 9 8 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                      · exact Or.inr (fast10 167814693540880 1 4 5 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 111274021712385 0 2 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 95286118593040 1 2 3 5 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 76594134810640 1 4 5 11 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 148658860982305 0 1 9 8 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 76594302580240 1 4 5 11 10 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_1 G b1_9))
  · rcases e26 G with r2_10|b2_10
    · rcases e54 G with r7_10|b7_10
      · rcases e21 G with r2_5|b2_5
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 160816467117825 0 10 8 9 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
          · rcases e22 G with r2_6|b2_6
            · rcases e18 G with r1_10|b1_10
              · rcases e58 G with r9_10|b9_10
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 161645395805985 0 1 10 8 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 167633445979425 0 1 7 6 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 161629373237025 0 1 10 7 6 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 3780737828385 0 1 10 7 6 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 3329766262305 0 1 10 7 6 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 161998650246945 0 1 10 7 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 57176056473345 0 3 11 10 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 162144762988065 0 1 10 7 6 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 88186825449505 0 1 9 8 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 163854126450465 0 1 6 7 10 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 162144762988065 0 1 10 7 6 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e34 G with r3_10|b3_10
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 3659321010465 0 1 10 8 9 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 88186858995745 0 1 9 8 11 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 113548634325025 0 1 4 9 8 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 88470324477985 0 1 4 5 11 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 371954321185 0 1 5 4 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 95075984146465 0 1 4 5 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 74185264463905 0 1 10 11 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 371417450785 0 1 5 4 9 8 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 224857253665 0 1 9 8 7 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
      · exact Or.inr (fast10 129967229304865 0 1 9 8 7 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
    · exact Or.inr (fast10 94560588105505 0 1 4 5 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_224 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (b0_11 : G.blue 0 11) (r5_10 : G.red 5 10) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e58 G with r9_10|b9_10
  · rcases e16 G with r1_8|b1_8
    · exact Or.inl (fast9 10183376332065 0 1 8 9 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 95137820789025 0 1 4 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e43 G with r5_7|b5_7
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 9931697959425 0 2 3 4 5 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 150634222743585 0 1 6 7 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 10447094034945 0 2 3 4 5 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_0 G r0_10))
              · rcases e54 G with r7_10|b7_10
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 150634826576385 0 2 3 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 150633936418305 0 6 7 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 111704586481920 2 4 5 7 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 150633902863905 0 1 7 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 113903072989440 2 7 5 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 80779750552065 0 2 3 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 175936483378465 0 1 8 3 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176220511889185 0 1 4 9 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 175954228110625 0 1 4 5 2 3 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 185844644411425 0 1 4 6 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e32 G with r3_8|b3_8
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 6960152850945 0 2 3 8 9 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 10446170318625 0 1 7 5 4 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 r9_10 (r10_0 G r0_10))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 150634222744065 0 2 6 7 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 150856439058945 0 2 9 8 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 176146651547425 0 1 9 8 7 6 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_11 (b11_0 G b0_11))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 8350863663360 2 3 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                  · exact Or.inr (fast10 186188849938465 0 1 4 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186178299430945 0 1 6 8 9 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 175954227127585 0 1 5 4 2 3 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 185831508051745 0 1 8 7 6 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186262081503265 0 1 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e50 G with r6_10|b6_10
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 5498437339425 0 1 7 6 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 150856436969985 0 2 9 8 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e22 G with r2_6|b2_6
                · rcases e54 G with r7_10|b7_10
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 5498688997665 0 1 6 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 5723201675520 2 3 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57724366125345 0 1 11 10 5 4 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 5051726065920 2 6 7 10 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 8068249370880 2 5 4 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 76485623251200 2 6 7 11 10 5 4 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_2 G r2_9))
                                  · exact Or.inr (fast10 175937302250785 0 1 8 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 185844581496865 0 1 4 5 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 80266620383745 0 2 3 11 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 80779751535105 0 2 3 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 62674427991585 0 1 11 4 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 111051808469505 0 2 6 7 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 6152125620480 2 3 4 5 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                                          · rcases e21 G with r2_5|b2_5
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 6006667157760 2 3 4 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                                              · rcases e40 G with r4_10|b4_10
                                                · rcases e49 G with r6_9|b6_9
                                                  · exact Or.inl (fast9 6006918816000 2 3 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                                                  · rcases e11 G with r1_3|b1_3
                                                    · exact Or.inl (fast9 9897875093025 0 1 3 4 5 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                    · rcases e20 G with r2_4|b2_4
                                                      · rcases e18 G with r1_10|b1_10
                                                        · rcases e4 G with r0_6|b0_6
                                                          · exact Or.inl (fast9 3300839999265 0 1 10 3 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                          · rcases e10 G with r1_2|b1_2
                                                            · rcases e5 G with r0_7|b0_7
                                                              · exact Or.inl (fast9 7699138167585 0 1 2 3 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                              · rcases e24 G with r2_8|b2_8
                                                                · rcases e7 G with r0_9|b0_9
                                                                  · exact Or.inl (fast9 8349423059745 0 1 2 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e6 G with r0_8|b0_8
                                                                    · exact Or.inl (fast9 8284998550305 0 1 2 3 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                                    · rcases e55 G with r7_11|b7_11
                                                                      · exact Or.inl (fast9 115450734527265 0 1 2 3 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 176220770086945 0 1 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 436634924065 0 1 3 2 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                            · exact Or.inr (fast10 371423003425 0 1 2 3 9 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                        · exact Or.inr (fast10 186325682815105 0 5 4 6 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 654825567265 0 1 3 2 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 186179974070305 0 1 5 8 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 508226144545 0 1 4 6 7 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_0 G b0_5))
                                        · exact Or.inr (fast10 176430013188385 0 1 4 5 7 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186325617836065 0 1 4 5 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 78653742723585 0 2 3 11 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 663123887905 0 1 4 5 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e10 G with r1_2|b1_2
                            · rcases e23 G with r2_7|b2_7
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 9896771150625 0 1 2 7 6 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 176365123489825 0 1 7 6 3 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176365056381985 0 1 7 2 3 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 176293115675425 0 1 2 3 9 8 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186043073953825 0 1 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e34 G with r3_10|b3_10
                  · rcases e59 G with r9_11|b9_11
                    · rcases e32 G with r3_8|b3_8
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 127977190885665 0 1 6 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 113613025063425 0 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 62947049563425 0 1 11 9 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 115809507029505 0 2 3 8 9 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 7176895871265 0 1 3 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 175953628705825 0 1 3 2 6 7 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 185840672376865 0 1 4 5 8 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 226145769505 0 1 9 8 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 115964122509825 0 2 3 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 176145326167585 0 1 9 8 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 7176895871265 0 1 3 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 176574787105825 0 1 3 2 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 185818912360225 0 1 4 5 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186042286538785 0 1 9 8 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_225 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (b0_11 : G.blue 0 11) (r5_10 : G.red 5 10) (b3_4 : G.blue 3 4) (r2_6 : G.red 2 6) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e12 G with r1_4|b1_4
    · rcases e34 G with r3_10|b3_10
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 9897051916065 0 1 4 5 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
        · rcases e50 G with r6_10|b6_10
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 150633181312545 0 1 4 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 10329400772385 0 1 4 5 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 9897873987105 0 1 4 5 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                · rcases e27 G with r2_11|b2_11
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 4834391623440 1 4 5 10 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_1 G r1_7))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e24 G with r2_8|b2_8
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 150976694810145 0 1 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 150929445975585 0 1 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 6150397585185 0 1 4 5 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 6049298057505 0 1 4 5 10 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 97858804188705 0 1 4 5 11 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 5499290618145 0 1 4 5 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 176146651574305 0 1 9 8 7 6 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 728121033505 0 1 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 186325684191265 0 1 5 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 128642965539105 0 1 4 5 10 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 175954227123745 0 1 5 4 3 2 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 185818877949985 0 1 5 6 7 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176146548689185 0 1 9 8 7 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 186042286538785 0 1 9 8 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186042246725665 0 1 9 8 7 6 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e32 G with r3_8|b3_8
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 151002510554145 0 1 6 2 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 7986649309440 2 3 8 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 111704352518400 2 6 7 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e26 G with r2_10|b2_10
              · rcases e34 G with r3_10|b3_10
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 10338858730785 0 1 7 6 2 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 113473044959745 0 2 9 8 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 94572898175265 0 1 8 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e19 G with r1_11|b1_11
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 62081873237025 0 1 11 2 3 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 62079608312865 0 1 11 2 3 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 63181116429345 0 1 11 2 3 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 62079466755105 0 1 11 2 3 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 61125980193825 0 1 11 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e49 G with r6_9|b6_9
                                                  · exact Or.inl (fast9 63179103163425 0 1 11 2 3 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
                                                  · rcases e6 G with r0_8|b0_8
                                                    · exact Or.inl (fast9 61061555684385 0 1 11 2 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e18 G with r1_10|b1_10
                                                      · rcases e45 G with r5_9|b5_9
                                                        · exact Or.inl (fast9 3740922054945 0 1 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                        · rcases e10 G with r1_2|b1_2
                                                          · rcases e38 G with r4_8|b4_8
                                                            · exact Or.inl (fast9 150658867360545 0 1 2 5 4 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e20 G with r2_4|b2_4
                                                              · rcases e42 G with r5_6|b5_6
                                                                · exact Or.inl (fast9 62674434327585 0 1 11 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                · rcases e48 G with r6_8|b6_8
                                                                  · exact Or.inl (fast9 150660020466465 0 1 2 7 6 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                                  · rcases e59 G with r9_11|b9_11
                                                                    · exact Or.inl (fast9 62968524375585 0 1 11 9 8 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                    · rcases e30 G with r3_6|b3_6
                                                                      · exact Or.inl (fast9 10476582888225 0 1 2 7 6 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 176576678613025 0 1 5 4 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                                              · rcases e30 G with r3_6|b3_6
                                                                · exact Or.inl (fast9 10476582888225 0 1 2 7 6 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 663413281825 0 1 4 2 3 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 663444865825 0 1 2 3 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 186261007630465 0 4 5 7 6 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 727579837825 0 5 4 3 2 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 582407706145 0 1 5 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 517983327265 0 1 5 2 3 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 186179089072225 0 6 7 8 9 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 10258646840865 0 1 3 8 9 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 94845922648320 2 3 8 9 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_2 G r2_6))
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 80633724875265 0 2 3 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 113613025063425 0 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e18 G with r1_10|b1_10
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 3734339864865 0 1 10 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                · rcases e23 G with r2_7|b2_7
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 3734625077025 0 1 10 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                    · rcases e24 G with r2_8|b2_8
                                                      · rcases e41 G with r4_11|b4_11
                                                        · exact Or.inl (fast9 91701847034145 0 1 10 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                        · rcases e10 G with r1_2|b1_2
                                                          · rcases e6 G with r0_8|b0_8
                                                            · exact Or.inl (fast9 129781031338785 0 1 2 5 4 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                                                            · rcases e20 G with r2_4|b2_4
                                                              · rcases e3 G with r0_5|b0_5
                                                                · exact Or.inl (fast9 8130383069985 0 1 2 3 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                                · rcases e7 G with r0_9|b0_9
                                                                  · exact Or.inl (fast9 7249910330145 0 1 2 4 5 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e44 G with r5_8|b5_8
                                                                    · exact Or.inl (fast9 98298924909345 0 1 2 3 11 9 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
                                                                    · rcases e30 G with r3_6|b3_6
                                                                      · exact Or.inl (fast9 151139966276385 0 1 2 6 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 176365660352545 0 1 3 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 663696520225 0 1 3 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                          · rcases e29 G with r3_5|b3_5
                                                            · exact Or.inl (fast9 3878361000225 0 1 10 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                            · exact Or.inr (fast10 582409929505 0 1 2 3 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 436635907105 0 1 3 2 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                  · rcases e1 G with r0_3|b0_3
                                                    · exact Or.inl (fast9 3813936502305 0 1 10 4 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 509008521505 0 1 6 5 4 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 186325683798145 0 4 5 6 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 654820652065 0 1 3 2 5 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 9915056075265 0 2 3 8 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 94848320282880 2 3 8 9 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_2 G r2_7))
                                          · exact Or.inr (fast10 186325613949985 0 1 3 2 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186325684191265 0 1 5 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 5787057987840 2 3 8 9 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                                      · exact Or.inr (fast10 176576680701985 0 1 3 4 5 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176576581153825 0 1 3 2 4 5 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186188848955425 0 1 5 4 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176356776708385 0 1 6 7 8 9 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186252381356065 0 1 6 7 8 9 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185818626291745 0 1 5 7 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e51 G with r6_11|b6_11
        · rcases e21 G with r2_5|b2_5
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 80781439414785 0 2 3 11 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e26 G with r2_10|b2_10
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 97857415702305 0 1 7 6 11 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_10 (r10_0 G r0_10))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 127557676599585 0 1 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e34 G with r3_10|b3_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 59405111927040 2 3 11 6 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 78067029062145 0 2 3 11 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 59993520349440 2 3 11 6 7 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 80264407045665 0 1 6 11 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 127545905590785 0 2 3 10 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 80266051203585 0 2 3 11 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 59375645690145 0 1 11 5 4 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 128133204476160 2 5 4 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                                · exact Or.inr (fast10 176575825211425 0 1 6 7 5 4 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 78719858254080 2 3 5 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                              · exact Or.inr (fast10 509645178145 0 1 5 3 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176292361695265 0 1 6 7 9 8 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_11 (b11_0 G b0_11))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 97856676840225 0 1 2 3 11 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_10 (r10_0 G r0_10))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 94588224160545 0 1 2 3 11 10 8 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) r5_6 (r6_0 G r0_6))
                                          · exact Or.inr (fast10 186179974070305 0 1 5 8 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186179089072225 0 6 7 8 9 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 185840668525345 0 1 2 3 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186325684191265 0 1 5 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186253270269985 0 1 4 3 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186261256241185 0 1 4 6 7 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176365651593505 0 1 4 6 7 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 185844644411425 0 1 4 6 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 78719855112705 0 2 3 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 728117957665 0 1 5 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e26 G with r2_10|b2_10
          · rcases e29 G with r3_5|b3_5
            · rcases e20 G with r2_4|b2_4
              · rcases e53 G with r7_9|b7_9
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 95178743496960 2 4 5 3 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9))
                  · exact Or.inr (fast10 185845251592225 0 1 5 4 3 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 176430968492065 0 1 5 4 3 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 175954227127585 0 1 5 4 2 3 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176147503992865 0 1 9 8 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 185844644411425 0 1 4 6 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e49 G with r6_9|b6_9
    · rcases e32 G with r3_8|b3_8
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 10258370015745 0 2 3 8 9 6 7 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_0 G r0_10))
        · rcases e27 G with r2_11|b2_11
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 10274434217505 0 1 7 6 9 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 151002510554145 0 1 6 2 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e44 G with r5_8|b5_8
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 150654572259105 0 1 4 5 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 76375658607105 0 2 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 76373117448705 0 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 10338078569505 0 1 3 2 6 9 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 151002464612865 0 2 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 150652257841665 0 2 3 8 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 150993978274305 0 2 3 8 9 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 113977700131600 1 3 2 4 5 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 185819736650785 0 1 3 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185818626291745 0 1 5 7 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186262050045985 0 1 6 4 5 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186043073953825 0 1 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 176146547706145 0 1 9 8 7 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 186043068731425 0 1 9 8 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 186262081503265 0 1 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_226 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (r2_9 : G.red 2 9) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e51 G with r6_11|b6_11
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 95137824966945 0 1 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e31 G with r3_7|b3_7
        · rcases e59 G with r9_11|b9_11
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 88250672777505 0 1 8 9 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 95138625898785 0 1 7 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e21 G with r2_5|b2_5
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 113903343509760 2 3 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 88614644424960 2 3 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 113903692427520 2 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 146742734496000 2 3 7 6 10 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_2 G r2_5))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 113903690330625 0 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e19 G with r1_11|b1_11
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 53293363521825 0 1 11 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 11439800799265 0 1 4 5 3 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 11027483940385 0 1 4 5 3 2 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 169476279894145 0 9 8 7 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 7325187327265 0 1 5 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 169325669742625 0 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 111276277666305 0 2 9 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · exact Or.inr (fast10 224790030625 0 1 9 8 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e20 G with r2_4|b2_4
          · rcases e32 G with r3_8|b3_8
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 92373850333440 2 3 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
              · rcases e59 G with r9_11|b9_11
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 88541623249185 0 1 7 6 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 126804620773665 0 1 10 8 9 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 105843149840640 2 3 8 9 5 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 111548899602945 0 2 3 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 76373167776000 2 3 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e34 G with r3_10|b3_10
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 109212554830080 2 3 10 8 9 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 53210357713185 0 1 11 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 169833009381505 0 4 5 6 7 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 53210357713185 0 1 11 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e7 G with r0_9|b0_9
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 76510556271105 0 2 3 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 11220474499105 0 1 9 8 4 5 7 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169476279894145 0 9 8 7 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 94783889109025 0 1 9 8 11 10 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                              · exact Or.inr (fast10 169326237939745 0 1 4 5 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 109214693925120 2 3 10 8 9 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 109212554830080 2 3 10 8 9 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 127977149510145 0 2 3 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 53212363114785 0 1 11 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 53212899985185 0 1 11 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 53210359809825 0 1 11 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 59405101992225 0 1 11 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e48 G with r6_8|b6_8
                                                · rcases e33 G with r3_9|b3_9
                                                  · exact Or.inl (fast9 57617120516385 0 1 11 10 3 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                                                  · rcases e26 G with r2_10|b2_10
                                                    · rcases e55 G with r7_11|b7_11
                                                      · exact Or.inl (fast9 60500066994465 0 1 11 7 6 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                      · rcases e38 G with r4_8|b4_8
                                                        · exact Or.inl (fast9 60498913888545 0 1 11 5 4 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                        · exact Or.inr (fast10 169687839342625 0 1 4 8 9 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 11477851539745 0 1 4 5 6 7 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                                                · rcases e55 G with r7_11|b7_11
                                                  · rcases e41 G with r4_11|b4_11
                                                    · rcases e29 G with r3_5|b3_5
                                                      · exact Or.inl (fast9 53356384250145 0 1 11 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                      · rcases e26 G with r2_10|b2_10
                                                        · rcases e10 G with r1_2|b1_2
                                                          · rcases e7 G with r0_9|b0_9
                                                            · exact Or.inl (fast9 106205956829985 0 1 2 4 5 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                            · rcases e23 G with r2_7|b2_7
                                                              · rcases e4 G with r0_6|b0_6
                                                                · exact Or.inl (fast9 123581392503585 0 1 2 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · exact Or.inl (fast9 53212614773025 0 1 11 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                                  · rcases e9 G with r0_11|b0_11
                                                                    · rcases e14 G with r1_6|b1_6
                                                                      · exact Or.inl (fast9 165506615104545 0 1 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                      · rcases e21 G with r2_5|b2_5
                                                                        · rcases e39 G with r4_9|b4_9
                                                                          · exact Or.inl (fast9 158763474961185 0 1 2 3 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                          · rcases e11 G with r1_3|b1_3
                                                                            · exact Or.inl (fast9 158690460513825 0 1 3 8 9 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                            · exact Or.inr (fast10 11440052580385 0 1 3 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                                                                        · exact Or.inr (fast10 727867155745 0 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                                    · exact Or.inr (fast10 186326506995745 0 1 4 5 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 727867151905 0 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 655642477345 0 1 2 3 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 11366366939425 0 1 4 5 9 8 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 76520876081185 0 1 4 11 10 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 169833832579105 0 1 4 5 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 11366903809825 0 1 4 5 9 8 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 224824813345 0 1 9 8 7 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 169833009381505 0 4 5 6 7 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169326488614945 0 1 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 70740664807680 2 4 5 11 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7))
                          · exact Or.inr (fast10 11366501158945 0 1 4 5 9 8 7 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11366366943265 0 1 4 5 9 8 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e46 G with r5_10|b5_10
              · rcases e59 G with r9_11|b9_11
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 94558880270625 0 1 7 6 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 130030140164385 0 1 8 9 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e55 G with r7_11|b7_11
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 88374379022625 0 1 6 7 11 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 96311477018880 2 3 6 7 11 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e26 G with r2_10|b2_10
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 63188639228160 2 3 11 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 53284530888960 2 3 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 78718167233025 0 2 3 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 130041026576640 2 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                          · exact Or.inr (fast10 728084280865 0 1 5 4 6 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 169550109233185 0 1 9 8 3 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 11026878990625 0 1 5 4 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 169351969994785 0 1 4 6 7 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 60842582810880 2 3 11 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                          · exact Or.inr (fast10 169769407086625 0 1 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e50 G with r6_10|b6_10
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 78719606718720 2 4 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                          · exact Or.inr (fast10 169696309768225 0 1 4 5 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11366786363425 0 1 4 5 9 8 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169694162286625 0 1 4 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169906020769825 0 1 4 6 7 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 11220192612385 0 1 9 8 3 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
          · rcases e42 G with r5_6|b5_6
            · rcases e32 G with r3_8|b3_8
              · rcases e58 G with r9_10|b9_10
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 113800331135265 0 1 7 6 5 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 130105699480065 0 2 3 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 113799508330785 0 1 6 5 4 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 130103159304705 0 2 3 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 113902587552000 2 3 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 224792246305 0 1 9 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 169549471704865 0 1 9 8 7 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 11649833788705 0 1 5 4 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 61127673258240 2 3 11 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                · exact Or.inr (fast10 11221005194785 0 1 9 8 3 2 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
            · rcases e27 G with r2_11|b2_11
              · rcases e59 G with r9_11|b9_11
                · rcases e34 G with r3_10|b3_10
                  · rcases e1 G with r0_3|b0_3
                    · rcases e41 G with r4_11|b4_11
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 97200277327905 0 1 7 6 11 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 127977150493185 0 2 3 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e33 G with r3_9|b3_9
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 53283368835105 0 1 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 225647621665 0 1 9 8 4 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                              · exact Or.inr (fast10 444690813985 0 1 4 2 3 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                            · exact Or.inr (fast10 169833008398465 0 5 4 6 7 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169326203660065 0 1 5 6 7 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 224789047585 0 1 9 8 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 11219897915425 0 1 9 8 7 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 169906222093345 0 1 4 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169326489597985 0 1 4 5 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e39 G with r4_9|b4_9
      · rcases e43 G with r5_7|b5_7
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 113903662014720 2 3 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 57610821116160 2 3 11 10 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7))
            · exact Or.inr (fast10 169549605402145 0 1 9 8 7 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169549612122145 0 1 9 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169696174538785 0 1 5 4 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 169549580664865 0 1 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_227 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (b2_9 : G.blue 2 9) (r0_3 : G.red 0 3) (r0_5 : G.red 0 5) (r2_11 : G.red 2 11) (b4_9 : G.blue 4 9) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · exact Or.inl (fast9 57610409644545 0 2 11 10 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
  · rcases e8 G with r0_10|b0_10
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 150634252953345 0 5 4 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e49 G with r6_9|b6_9
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 57610670703105 0 2 11 10 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 148804309354785 0 1 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 63187659543585 0 1 11 2 3 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e34 G with r3_10|b3_10
                · rcases e28 G with r3_4|b3_4
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 150920939726625 0 1 8 9 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 57610661302785 0 2 11 10 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 8066025665025 0 2 3 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 186033831957520 1 8 9 2 3 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 76456440902145 0 2 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 662586161185 0 1 5 7 6 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 186261996520720 1 5 4 3 2 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 186231193569040 1 5 4 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e19 G with r1_11|b1_11
          · rcases e43 G with r5_7|b5_7
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 62673865162785 0 1 11 3 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 10412416315905 0 2 3 6 7 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 131980924573185 0 5 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 57198353866785 0 1 11 10 8 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                    · exact Or.inr (fast10 525683955745 0 1 5 4 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
            · rcases e28 G with r3_4|b3_4
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 63187565494305 0 1 11 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 57176057475105 0 1 11 10 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 62706530276385 0 1 11 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e32 G with r3_8|b3_8
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 148460711991585 0 1 7 6 3 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 52778010965025 0 1 11 2 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 57608406331425 0 1 11 10 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 126461027046945 0 1 10 8 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 115964119303425 0 5 4 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169875958101520 1 5 4 6 7 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_1 G b1_10))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e4 G with r0_6|b0_6
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 52778010965025 0 1 11 2 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 113902535001345 0 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 57608406331425 0 1 11 10 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 95247077251105 0 1 5 4 11 10 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 95212885245985 0 1 5 4 11 10 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                              · exact Or.inr (fast10 76418895800080 1 5 4 11 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 115964119303425 0 5 4 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 167827831333120 2 3 8 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                          · exact Or.inr (fast10 234771469345 0 1 9 2 3 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186262081503265 0 1 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e6 G with r0_8|b0_8
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 61613285594145 0 1 11 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e5 G with r0_7|b0_7
                      · rcases e26 G with r2_10|b2_10
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 59953457939745 0 1 11 3 2 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 58293846308385 0 1 11 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 131980637259105 0 7 6 3 2 1 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (fast10 149161535353360 1 2 3 4 5 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 113903119910145 0 7 6 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 8386078070305 0 1 5 4 3 2 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e59 G with r9_11|b9_11
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 123734585267745 0 1 7 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 62968616220705 0 1 11 9 8 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 123579171090945 0 2 3 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 95110594561825 0 1 5 4 11 10 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 151116817126945 0 1 5 4 3 2 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 518234854945 0 1 5 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 186300652344865 0 1 5 4 3 2 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 526539576865 0 1 5 4 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
          · rcases e34 G with r3_10|b3_10
            · rcases e28 G with r3_4|b3_4
              · rcases e46 G with r5_10|b5_10
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 131942277207585 0 1 7 6 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 92371871626785 0 1 8 10 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 148434126719265 0 1 6 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 113902535001345 0 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 57176057475585 0 2 11 10 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e29 G with r3_5|b3_5
                              · rcases e44 G with r5_8|b5_8
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 151139904664065 0 2 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 148459845073185 0 1 3 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 94834902246160 1 3 2 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                                · exact Or.inr (fast10 57901905805345 0 1 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 701245065505 0 1 8 7 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 186325682817040 1 5 4 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e6 G with r0_8|b0_8
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 57763022918145 0 2 11 10 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 70371302069025 0 1 2 11 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 75868727108385 0 1 2 11 10 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113902535001345 0 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 57902724677665 0 1 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 186042255082000 1 2 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 57838300168225 0 1 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 57765822595105 0 1 11 10 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
              · rcases e54 G with r7_10|b7_10
                · rcases e6 G with r0_8|b0_8
                  · rcases e4 G with r0_6|b0_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 130332191896065 0 2 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 7178309087745 0 2 3 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e22 G with r2_6|b2_6
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 6628553798145 0 2 3 6 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 129743791337985 0 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 9897871889985 0 5 4 1 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 6598489028385 0 1 3 6 7 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 131981207680545 0 1 3 7 6 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 8286686426145 0 1 3 2 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 186368951276560 1 5 4 2 3 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 8836163777025 0 2 3 6 7 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 78067030045185 0 2 3 11 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 176220519408400 1 3 2 9 8 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_1 G b1_11))
                                      · exact Or.inr (fast10 186115546424080 1 3 2 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 186094361912080 1 3 2 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 176576677496080 1 5 4 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_1 G b1_11))
                          · exact Or.inr (fast10 186325682817040 1 5 4 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 517983196705 0 1 5 4 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 526539576865 0 1 5 4 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 186232049190160 1 5 4 3 2 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 186231193569040 1 5 4 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
    · rcases e55 G with r7_11|b7_11
      · rcases e26 G with r2_10|b2_10
        · rcases e47 G with r5_11|b5_11
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 73669268754945 0 2 10 11 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 148803513496065 0 2 3 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
              · rcases e57 G with r8_11|b8_11
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 105584600297985 0 2 3 6 7 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e34 G with r3_10|b3_10
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 87962662701345 0 1 4 5 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 148434951624225 0 1 7 6 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 95684405532705 0 1 6 7 11 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 127977150493185 0 2 3 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 106069931078145 0 2 3 6 7 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 169687551311905 0 1 5 8 9 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169833076621345 0 1 5 4 7 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 11477850560545 0 1 5 4 6 7 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169841884659745 0 1 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169549580664865 0 1 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 11576634771745 0 1 5 4 6 7 8 9 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_0 G b0_10))
      · rcases e48 G with r6_8|b6_8
        · rcases e28 G with r3_4|b3_4
          · rcases e44 G with r5_8|b5_8
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 148459845073185 0 1 3 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
              · exact Or.inr (fast10 169670653391905 0 1 3 2 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169687836393505 0 1 5 8 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169807977928225 0 1 5 4 3 2 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169833831596065 0 1 5 4 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
end WildCycles.Offset
