import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_789 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (_r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r0_11 : G.red 0 11) (r7_9 : G.red 7 9) (r7_11 : G.red 7 11) (b2_4 : G.blue 2 4) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e7 G with r0_9|b0_9
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 167414872434465 0 1 8 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e14 G with r1_6|b1_6
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 167264085540945 0 9 7 6 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 158481692784705 0 9 8 1 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
            · rcases e39 G with r4_9|b4_9
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 619607250465 0 1 6 7 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 158546693193825 0 8 9 4 5 1 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e11 G with r1_3|b1_3
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 167621299295265 0 1 8 2 3 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 167608498271265 0 1 3 2 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 167607396597825 0 7 6 1 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 150676635412225 0 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 9940824896545 0 1 3 2 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 9459502232065 0 2 3 5 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · rcases e48 G with r6_8|b6_8
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 167488205647905 0 1 6 8 9 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e11 G with r1_3|b1_3
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 158765479375905 0 1 3 2 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 106173861737505 0 1 3 2 5 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 106173861998625 0 1 3 4 5 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 158356610691105 0 1 3 7 6 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 158837646569505 0 1 3 7 6 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 186116086309120 2 3 5 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 76529459011840 2 3 5 11 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8))
                      · exact Or.inr (fast10 167127751670305 0 1 3 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 183990110920960 2 3 5 4 9 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11))
                · exact Or.inr (fast10 186189100622080 2 3 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e45 G with r5_9|b5_9
          · rcases e41 G with r4_11|b4_11
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 95178743611425 0 1 5 4 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
              · rcases e35 G with r3_11|b3_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 88613768685345 0 1 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 158701309919265 0 1 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 105843177910305 0 1 8 9 4 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 158617443862305 0 1 8 9 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 158675422705185 0 1 5 4 9 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74149935009825 0 1 10 11 3 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 3659488917025 0 1 10 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 5524462143265 0 1 6 7 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 4831897426465 0 1 6 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111051807488545 0 1 6 7 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 111051807365665 0 1 6 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 6005496781345 0 1 6 7 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 9523926741505 0 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 4412383140385 0 1 8 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_790 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r0_11 : G.red 0 11) (b7_9 : G.blue 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e8 G with r0_10|b0_10
    · rcases e16 G with r1_8|b1_8
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 150647387219745 0 1 8 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e15 G with r1_7|b1_7
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 158619131738145 0 1 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
            · rcases e41 G with r4_11|b4_11
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 150634505463585 0 1 5 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 150857773508385 0 1 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e18 G with r1_10|b1_10
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 87963232138785 0 1 5 4 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 133328670316065 0 1 8 9 3 2 11 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) r4_10 (r10_0 G r0_10))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 115449534104865 0 1 7 3 2 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 95140408472065 0 2 3 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 7179478577665 0 2 3 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 3317166479905 0 1 10 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57196189030945 0 1 11 10 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · rcases e4 G with r0_6|b0_6
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 151067723564865 0 6 7 1 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 95277813080320 2 3 5 4 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9))
                · exact Or.inr (fast10 113902704996865 0 2 3 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
          · exact Or.inr (fast10 297267599905 0 1 7 9 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 11585511043585 0 2 3 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
  · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_791 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b0_11 : G.blue 0 11) (r6_9 : G.red 6 9) (r7_8 : G.red 7 8) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e26 G with r2_10|b2_10
    · exact Or.inl (fast9 111671165256720 1 5 4 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 620491990305 0 1 5 4 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 581584507920 1 5 4 2 3 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
        · exact Or.inr (fast10 9521998358305 0 1 6 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e45 G with r5_9|b5_9
    · rcases e8 G with r0_10|b0_10
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 150840660748065 0 1 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 150978673508385 0 1 5 4 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e10 G with r1_2|b1_2
            · rcases e14 G with r1_6|b1_6
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 10330528284705 0 1 6 7 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                · rcases e16 G with r1_8|b1_8
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 150841135030305 0 1 9 5 4 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 482488173345 0 1 2 3 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 150931428605985 0 1 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 150978670117665 0 1 2 3 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 150909905928225 0 1 6 9 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 185853557420545 0 2 3 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186333733937185 0 1 7 6 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 150978670117665 0 1 2 3 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 167413537004065 0 1 8 9 3 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 150978670117665 0 1 2 3 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 186332911789345 0 1 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e10 G with r1_2|b1_2
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 95177557881360 1 2 3 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_1 G r1_9))
          · rcases e33 G with r3_9|b3_9
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 123421884690960 1 2 3 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 132217977188880 1 2 3 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                · rcases e48 G with r6_8|b6_8
                  · rcases e15 G with r1_7|b1_7
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 645411582480 1 2 3 7 6 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_1 G r1_9))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 444937286160 1 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 482488173345 0 1 2 3 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 93013539828240 1 2 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 74248551924240 1 2 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 167560750314000 1 2 3 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_1 G r1_11))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 298342429200 1 2 3 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 167633731203600 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 123422481864225 0 1 5 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e18 G with r1_10|b1_10
                                                · exact Or.inl (fast9 74184168333345 0 1 10 11 7 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 179221812381985 0 1 10 6 7 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                                            · rcases e16 G with r1_8|b1_8
                                              · rcases e24 G with r2_8|b2_8
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 315230287905 0 1 5 9 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 9459250573825 0 2 3 5 4 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 186397323646465 0 6 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 5787905193505 0 1 8 9 10 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_4 b4_7 (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 185818597914145 0 1 6 7 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 95074620813840 1 2 3 7 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 298342429200 1 2 3 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                                        · exact Or.inr (fast10 185818597914145 0 1 6 7 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 57177445787425 0 1 11 10 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 57543980718625 0 1 11 10 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 186334555943425 0 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818346255905 0 1 7 6 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 111327441334800 1 2 3 9 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                      · exact Or.inr (fast10 186397390877185 0 2 3 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185853557420545 0 2 3 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e19 G with r1_11|b1_11
              · rcases e48 G with r6_8|b6_8
                · rcases e5 G with r0_7|b0_7
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 483593110305 0 1 2 3 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 57619541655585 0 1 11 10 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 53221495406625 0 1 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 74248551924240 1 2 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 507972760080 1 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 111083289330465 0 1 2 3 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 105851888109345 0 1 5 9 8 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                                    · exact Or.inr (fast10 167568153467425 0 1 4 5 3 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 151075479050785 0 1 4 5 3 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 185818346255905 0 1 7 6 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333448660225 0 7 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e47 G with r5_11|b5_11
                  · rcases e5 G with r0_7|b0_7
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 92842569499425 0 1 2 10 11 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e16 G with r1_8|b1_8
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 111053098205985 0 1 2 3 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 76384218120225 0 1 5 11 10 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 95041590853665 0 1 4 5 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 186397390877185 0 2 3 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186259981161505 0 1 4 2 3 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185830423754785 0 1 8 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185853557420545 0 2 3 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186333448660225 0 7 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 169621252944385 0 2 3 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 57608405350945 0 1 11 10 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · rcases e48 G with r6_8|b6_8
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 93013542109200 1 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e5 G with r0_7|b0_7
                · rcases e33 G with r3_9|b3_9
                  · rcases e41 G with r4_11|b4_11
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 94560419350305 0 1 5 4 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 88513105393185 0 1 5 4 11 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 95110175158305 0 1 5 4 11 10 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 94594896494625 0 1 5 4 11 10 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 88615496712225 0 1 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 9522065589025 0 1 2 3 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e46 G with r5_10|b5_10
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 141083505092385 0 1 5 4 9 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 148711366743585 0 1 5 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 380376475425 0 1 5 4 9 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 92803911647265 0 1 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 184271282520865 0 1 2 3 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 380376475425 0 1 5 4 9 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 444934935585 0 1 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 148711366743585 0 1 5 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 141083505092385 0 1 5 4 9 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 148780086485025 0 1 5 4 9 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 346150954785 0 1 5 4 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 111567297511440 1 5 4 7 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                                              · exact Or.inr (fast10 185818882147105 0 1 2 6 7 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 184271282520865 0 1 2 3 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 185819735671585 0 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 185818346255905 0 1 7 6 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185851880695585 0 1 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186332866700065 0 1 2 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e19 G with r1_11|b1_11
                  · rcases e25 G with r2_9|b2_9
                    · rcases e39 G with r4_9|b4_9
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 167402342150160 1 5 4 9 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 158606567892240 1 5 4 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                          · exact Or.inr (fast10 148436910752545 0 1 2 3 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 11584119531265 0 7 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169325383411585 0 7 6 4 5 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 185851947926305 0 1 2 3 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186334555931425 0 1 2 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e10 G with r1_2|b1_2
      · rcases e30 G with r3_6|b3_6
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 113251116921360 1 2 3 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
          · rcases e5 G with r0_7|b0_7
            · rcases e16 G with r1_8|b1_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150922818773025 0 1 8 9 6 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 141182369809185 0 1 2 3 6 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 113251115938320 1 2 3 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 483590890785 0 1 4 5 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 123421883707920 1 2 3 9 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 123421884690960 1 2 3 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 517900296225 0 1 4 5 6 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 363294062625 0 1 4 8 9 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 151004406362640 1 2 3 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                                          · exact Or.inr (fast10 74174093957665 0 1 10 11 4 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 185818346255905 0 1 7 6 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 11585511043585 0 2 3 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 186333740204545 0 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 151004406362640 1 2 3 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (fast10 179808810399265 0 1 10 5 4 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 185818346255905 0 1 7 6 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186332867679265 0 1 4 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186105233696545 0 1 8 9 5 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e24 G with r2_8|b2_8
              · rcases e19 G with r1_11|b1_11
                · rcases e33 G with r3_9|b3_9
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150978670117665 0 1 2 3 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 167560683221520 1 2 6 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 4834681434625 0 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186333454685185 0 7 6 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333448660225 0 7 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 185852417566465 0 7 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186332934910465 0 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e28 G with r3_4|b3_4
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 654817051920 1 5 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
          · exact Or.inr (fast10 186332934898465 0 1 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186332867805985 0 1 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_792 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (r3_5 : G.red 3 5) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 94560033472545 0 1 5 4 11 10 7 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_6 (r6_0 G r0_6))
  · rcases e21 G with r2_5|b2_5
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 148435684119585 0 1 5 2 3 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
      · rcases e55 G with r7_11|b7_11
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150635075884065 0 1 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e23 G with r2_7|b2_7
            · rcases e58 G with r9_10|b9_10
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 8286605693985 0 1 5 2 3 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 9416551191585 0 1 5 2 3 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 8286688527120 1 5 2 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 148870280782080 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 96247536165120 2 3 5 4 11 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 130087103504640 2 3 6 7 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e11 G with r1_3|b1_3
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 130103209631760 1 3 6 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 95074479252240 1 3 2 7 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 146524546801920 2 3 8 9 10 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_2 G r2_5))
                                      · exact Or.inr (fast10 241683569185 0 1 9 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 95074479252240 1 3 2 7 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                                    · exact Or.inr (fast10 113491383549985 0 1 9 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 95074529583360 2 3 6 7 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                · exact Or.inr (fast10 711226504225 0 1 3 2 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 169614005174305 0 1 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e32 G with r3_8|b3_8
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 654281045025 0 1 5 2 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 88001198982945 0 1 5 4 11 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 132231579705600 2 3 8 9 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 132377605063440 1 5 2 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167127750300705 0 1 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 148732840730640 1 5 4 9 8 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 75868854773520 1 5 4 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 94559882483745 0 1 5 4 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 186332934906625 0 3 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186059967496225 0 1 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 129743791338000 1 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                              · exact Or.inr (fast10 6004541047585 0 1 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e19 G with r1_11|b1_11
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 158846515430160 1 5 2 3 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 158628176946960 1 5 4 9 8 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 r7_11 (r11_1 G r1_11))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 167127749448720 1 5 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 94559882483745 0 1 5 4 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 167140382491920 1 5 8 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                                          · exact Or.inr (fast10 370247510305 0 1 7 6 9 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 6005237262625 0 1 7 6 10 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 150676915451425 0 1 7 6 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 130041311789185 0 4 5 9 8 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 169841065787425 0 1 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e51 G with r6_11|b6_11
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 131943915082785 0 1 5 2 3 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e44 G with r5_8|b5_8
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 132304692322560 2 3 5 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 123508633248000 2 3 5 8 9 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 53429467633185 0 1 11 6 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 52816630543905 0 1 11 6 7 2 3 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_8 (r8_0 G r0_8))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 158619704255760 1 5 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 87962913380385 0 1 5 4 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 167127749448720 1 5 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 160529577956880 1 10 7 6 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_1 G r1_11))
                                          · exact Or.inr (fast10 3597723526945 0 1 10 9 8 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 123371196391680 2 3 9 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 75868854777360 1 5 4 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
                                    · exact Or.inr (fast10 169687547654785 0 2 3 8 9 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 57754593617185 0 1 11 10 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_0 G b0_6))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e59 G with r9_11|b9_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 123733816661025 0 1 5 2 3 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 141357946524705 0 1 5 2 3 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 123735409443600 1 5 2 3 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 123581647560960 2 3 5 4 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 87962913380385 0 1 5 4 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 129743791338000 1 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                                          · exact Or.inr (fast10 372210410305 0 3 2 1 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 92599505024545 0 1 9 10 11 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 76101073764385 0 1 9 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 57546815045665 0 1 11 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 129743791338000 1 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 148868013114145 0 1 2 3 8 9 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e45 G with r5_9|b5_9
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 92948233850880 3 6 7 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8))
                · rcases e59 G with r9_11|b9_11
                  · rcases e19 G with r1_11|b1_11
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 123735326610465 0 1 5 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 141357946524705 0 1 5 2 3 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 123735409443600 1 5 2 3 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 158555279746320 1 5 9 8 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 158910939939600 1 5 2 3 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 162729166075920 1 5 4 10 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_1 G r1_11))
                                    · exact Or.inr (fast10 111276311840545 0 1 9 8 10 11 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (fast10 169339127268385 0 1 8 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11220468454945 0 1 9 8 3 2 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 57198378641185 0 1 11 10 8 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 76100814272545 0 1 9 11 10 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e57 G with r8_11|b8_11
                · rcases e32 G with r3_8|b3_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 123799751119905 0 1 5 2 3 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 140778125939745 0 1 5 2 3 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167127750300705 0 1 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 186333740204545 0 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e15 G with r1_7|b1_7
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 140778125939745 0 1 5 2 3 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_0 G r0_8))
                        · exact Or.inr (fast10 251092375585 0 1 9 5 4 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 507788219425 0 1 7 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 76100814272545 0 1 9 11 10 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 169841065787905 0 2 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e33 G with r3_9|b3_9
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 93012658360320 3 6 7 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9))
            · rcases e27 G with r2_11|b2_11
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 97858685793825 0 1 5 4 11 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 r7_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 169550399537185 0 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 158555283261985 0 1 9 8 5 4 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))
          · exact Or.inr (fast10 130041023967745 0 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
    · rcases e27 G with r2_11|b2_11
      · rcases e51 G with r6_11|b6_11
        · rcases e34 G with r3_10|b3_10
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 87963483797025 0 1 5 4 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e32 G with r3_8|b3_8
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 88613768689185 0 1 5 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 88001568079905 0 1 5 4 11 6 7 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_0 G r0_8))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 92948233850880 3 6 7 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 158628042727440 1 5 4 9 8 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 115450989004065 0 1 5 3 2 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 127544801633040 1 3 2 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                                · exact Or.inr (fast10 662017701505 0 7 6 4 5 2 3 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 5723739653665 0 1 9 8 10 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 150882206643745 0 1 9 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 226181535265 0 1 9 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 5721073215265 0 1 9 8 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 111274140109345 0 1 9 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
      · exact Or.inr (fast10 111274189457185 0 1 9 8 10 11 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))

theorem b910_793 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (r3_5 : G.red 3 5) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e46 G with r5_10|b5_10
    · rcases e7 G with r0_9|b0_9
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 5052226889505 0 1 5 10 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 88581019564065 0 1 5 4 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 95212717473825 0 1 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e9 G with r0_11|b0_11
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 88615496712225 0 1 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 88615379300385 0 1 5 4 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 164928094225185 0 1 2 3 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 95178491953185 0 1 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 167127649903905 0 1 5 4 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e8 G with r0_10|b0_10
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 167127750296865 0 1 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 109471292915745 0 1 10 7 6 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 123799583342625 0 1 5 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 150634824225825 0 1 5 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 73690491914785 0 1 10 11 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 111274171566625 0 1 9 8 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 123799583342625 0 1 5 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 169567288579105 0 1 9 2 3 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169346375041825 0 1 2 3 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 167127650886945 0 1 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 111274140109345 0 1 9 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 57794430527265 0 1 11 10 7 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 111274140109345 0 1 9 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 87997274102305 0 1 4 5 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 129763992224545 0 1 2 3 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 148435684119585 0 1 5 2 3 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · exact Or.inr (fast10 57608548026145 0 1 11 10 8 9 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_0 G b0_4))
                          · exact Or.inr (fast10 57197817498145 0 1 11 10 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                    · exact Or.inr (fast10 242502441505 0 1 9 5 4 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 186059962995745 0 1 9 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e27 G with r2_11|b2_11
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 113251999302945 0 1 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
          · rcases e6 G with r0_8|b0_8
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 88551072202785 0 1 5 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 105593787401505 0 1 5 3 2 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 106143408997665 0 1 5 3 2 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 4987802380065 0 1 5 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 88549344179745 0 1 5 4 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e40 G with r4_10|b4_10
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 5537826895905 0 1 5 4 10 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 163828846589985 0 1 5 4 10 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 186059140917025 0 1 9 7 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e21 G with r2_5|b2_5
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 8286605693985 0 1 5 2 3 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 148474338235425 0 1 5 2 3 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 94781473004065 0 1 9 8 11 10 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 5721071982625 0 1 9 8 10 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_0 G b0_6))
                              · exact Or.inr (fast10 7177763133985 0 1 7 6 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 132667318546945 0 2 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57610409646625 0 1 11 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · rcases e47 G with r5_11|b5_11
              · rcases e16 G with r1_8|b1_8
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 88551070905360 1 5 3 2 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 70958499194640 1 5 4 11 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 95148291666960 1 5 3 2 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_1 G r1_8))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 94598670070800 1 5 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_1 G r1_8))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 163828846589985 0 1 5 4 10 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 88549885359120 1 7 3 2 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                                · exact Or.inr (fast10 186332934910465 0 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186333733606945 0 1 7 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e42 G with r5_6|b5_6
                            · rcases e19 G with r1_11|b1_11
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 123433075103265 0 1 8 9 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 148448574723105 0 1 8 2 3 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 158331373320225 0 1 4 5 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 4833851709985 0 1 4 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 186059140917025 0 1 9 7 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 57836130629665 0 1 11 10 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 5721038428705 0 1 9 8 10 4 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 9239895028225 0 2 3 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · rcases e40 G with r4_10|b4_10
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 92361277535760 1 5 4 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 167424103031040 2 3 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 167470243979520 2 3 7 6 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 167487356739840 2 3 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 163828846589985 0 1 5 4 10 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · rcases e15 G with r1_7|b1_7
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 113251848590625 0 1 5 4 2 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 148434884904225 0 1 7 3 2 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                      · rcases e25 G with r2_9|b2_9
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 132313180550160 1 5 3 2 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 76281037424400 1 5 4 11 10 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_1 G r1_7))
                                            · exact Or.inr (fast10 92592918272545 0 1 9 10 11 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 186059962995745 0 1 9 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 113250512946465 0 1 7 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 224792246305 0 1 9 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 186334270468705 0 2 3 6 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 163828846589985 0 1 5 4 10 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 186332934910465 0 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 128196994801920 2 3 7 10 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e37 G with r4_7|b4_7
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 158846516477985 0 1 5 3 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 167127652123425 0 1 2 3 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 158365379749665 0 1 5 4 7 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 158910940987425 0 1 5 3 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 167127701021985 0 1 6 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 167127650030625 0 1 5 2 3 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e43 G with r5_7|b5_7
                                                · rcases e51 G with r6_11|b6_11
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 158846684255265 0 1 5 2 3 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 7179474387745 0 1 2 3 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 132667345814305 0 1 2 3 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 727869375265 0 1 2 3 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 5721071982625 0 1 9 8 10 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_0 G b0_6))
                                        · exact Or.inr (fast10 95283984155425 0 1 2 3 11 10 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 149095579009825 0 1 2 3 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 5721038428705 0 1 9 8 10 4 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 5722910136865 0 1 9 8 10 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 186105345893665 0 1 8 9 2 3 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 94781473004065 0 1 9 8 11 10 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132667318546945 0 2 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e5 G with r0_7|b0_7
          · rcases e12 G with r1_4|b1_4
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 57176057087760 1 4 11 10 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_1 G r1_5))
              · rcases e3 G with r0_5|b0_5
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 148436492178465 0 1 4 2 3 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 436212041505 0 1 4 5 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 70885592727585 0 1 4 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 131943816905505 0 1 2 3 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 148436490081825 0 1 4 5 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 148732844900385 0 1 4 9 8 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 166462199365665 0 1 4 5 8 9 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 158361891067425 0 1 4 5 3 2 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 158774207926305 0 1 4 5 3 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                                          · rcases e51 G with r6_11|b6_11
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 158701059244065 0 1 4 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                                              · rcases e18 G with r1_10|b1_10
                                                · rcases e4 G with r0_6|b0_6
                                                  · exact Or.inl (fast9 148435835768865 0 1 4 5 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 76373285208865 0 1 2 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                · exact Or.inr (fast10 3659453143585 0 1 10 8 9 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                            · rcases e43 G with r5_7|b5_7
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 167127650886945 0 1 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 132667349992225 0 1 2 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 151322021331745 0 1 2 4 5 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 186332945466145 0 1 2 3 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 132377607340065 0 1 4 5 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 167844721476385 0 1 2 3 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132667318534945 0 1 2 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 75868291694625 0 1 4 11 10 6 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
                      · exact Or.inr (fast10 167349228800545 0 1 9 8 5 4 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 111274157999905 0 1 9 8 10 11 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 132667312133665 0 1 4 6 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 111276848088865 0 1 9 8 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 5721037445665 0 1 9 8 10 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 111276026010145 0 1 9 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_794 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (b3_5 : G.blue 3 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e52 G with r7_8|b7_8
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 95212717473825 0 1 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e27 G with r2_11|b2_11
        · rcases e15 G with r1_7|b1_7
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 88001735849505 0 1 5 4 11 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 94560268357665 0 1 5 4 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
              · rcases e51 G with r6_11|b6_11
                · rcases e45 G with r5_9|b5_9
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 113475588195600 1 5 9 8 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 87963232138785 0 1 5 4 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 150994682323200 2 3 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 5721073219105 0 1 9 8 10 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 87963232138785 0 1 5 4 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 78067878024720 1 5 4 11 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                          · exact Or.inr (fast10 111274189484065 0 1 9 8 10 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 5721073219105 0 1 9 8 10 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 150884185341985 0 1 9 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 111274140147745 0 1 9 8 10 11 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 88001735849505 0 1 5 4 11 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
            · exact Or.inr (fast10 663409209985 0 2 3 5 4 6 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e4 G with r0_6|b0_6
          · rcases e12 G with r1_4|b1_4
            · rcases e53 G with r7_9|b7_9
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 8798127482145 0 1 4 5 2 3 7 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) (r6_0 G r0_6))
                · rcases e51 G with r6_11|b6_11
                  · rcases e5 G with r0_7|b0_7
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 148457310584865 0 1 4 5 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 148779433132065 0 1 4 5 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 148796608806945 0 1 4 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 94560268357665 0 1 5 4 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                              · exact Or.inr (fast10 148666002549025 0 1 9 5 4 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 132667300644385 0 1 6 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132667837515265 0 7 6 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 111274140109345 0 1 9 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 132667282773505 0 6 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 224790026785 0 1 9 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 5721005988385 0 1 9 8 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_795 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (r4_11 : G.red 4 11) (b7_10 : G.blue 7 10) (r2_5 : G.red 2 5) (r3_4 : G.red 3 4) (r8_11 : G.red 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · exact Or.inl (fast9 123798140900385 0 1 5 2 3 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
  · rcases e29 G with r3_5|b3_5
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 123515551883520 2 3 7 6 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
      · rcases e27 G with r2_11|b2_11
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 87963232138785 0 1 5 4 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e44 G with r5_8|b5_8
            · rcases e50 G with r6_10|b6_10
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 167488275882240 2 3 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 113252250961185 0 1 5 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 111081620578560 2 3 7 6 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 94560268096545 0 1 5 2 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · exact Or.inr (fast10 5722625059105 0 1 9 8 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
              · rcases e8 G with r0_10|b0_10
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 150633905079585 0 1 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 151075477804065 0 1 5 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 150663164282145 0 1 4 3 2 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 7178299873825 0 1 4 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e45 G with r5_9|b5_9
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 158764346384640 2 3 7 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 105851888109345 0 1 5 9 8 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 88186569127440 1 5 9 8 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 53364976407585 0 1 11 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 105849472780065 0 1 5 9 8 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_0 G r0_4))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 105851770794240 2 4 5 9 8 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6))
                                      · rcases e33 G with r3_9|b3_9
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 106132940297505 0 1 5 4 2 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 88468617765120 2 3 7 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                            · rcases e23 G with r2_7|b2_7
                                              · rcases e46 G with r5_10|b5_10
                                                · exact Or.inl (fast9 92868202103040 2 4 5 10 11 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_2 G r2_7))
                                                · exact Or.inr (fast10 5721037449505 0 1 9 8 10 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 113475267373345 0 1 9 8 6 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 141180748243200 2 3 7 6 5 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_2 G r2_4))
                                            · exact Or.inr (fast10 6895445881345 0 2 3 9 8 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 9238535099425 0 1 6 2 3 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 150859207278625 0 1 9 8 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148659102587425 0 1 9 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e35 G with r3_11|b3_11
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 140777555519265 0 1 5 6 7 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 53139606638625 0 1 11 8 9 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 5722625059105 0 1 9 8 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 5722633472545 0 1 9 8 10 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                · exact Or.inr (fast10 132667295425825 0 1 6 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 130038784133665 0 1 6 9 8 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e23 G with r2_7|b2_7
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 88470155722785 0 1 5 4 11 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_0 G r0_7))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 111052975195920 1 5 4 3 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_1 G r1_6))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 113548469633280 2 4 5 9 8 11 10 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_2 G r2_7))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 70805093556480 2 3 4 11 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7))
                                    · exact Or.inr (fast10 5722633472545 0 1 9 8 10 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                              · exact Or.inr (fast10 92877208171105 0 2 3 10 11 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 106132940297505 0 1 5 4 2 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 123514672945185 0 1 5 4 9 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 57755868662305 0 1 11 10 7 6 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57610661308705 0 1 11 10 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 57755868109345 0 1 11 10 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e34 G with r3_10|b3_10
                      · rcases e20 G with r2_4|b2_4
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 167488158593280 2 4 5 8 9 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 113252117021985 0 1 5 4 2 11 10 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_0 G r0_7))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 148472727889185 0 1 5 4 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 94560300790800 1 5 4 2 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_1 G r1_6))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 158365764506640 1 5 4 2 3 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_1 G r1_11))
                                      · rcases e9 G with r0_11|b0_11
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 165442143409185 0 1 5 2 3 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 167127465096225 0 1 5 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e12 G with r1_4|b1_4
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 158626033665825 0 1 4 9 8 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                · rcases e33 G with r3_9|b3_9
                                                  · exact Or.inl (fast9 158772064637985 0 1 4 2 3 9 8 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_0 G r0_11))
                                                  · rcases e51 G with r6_11|b6_11
                                                    · exact Or.inl (fast9 158331692082465 0 1 4 5 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                                    · rcases e15 G with r1_7|b1_7
                                                      · exact Or.inl (fast9 158364847195425 0 1 7 3 2 4 5 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_8 r8_11 (r11_0 G r0_11))
                                                      · exact Or.inr (fast10 95138693028385 0 1 7 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 8068251453985 0 1 4 5 9 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                        · rcases e33 G with r3_9|b3_9
                                          · rcases e37 G with r4_7|b4_7
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 167127464244240 1 5 4 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_1 G r1_11))
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 141179873743905 0 1 5 2 3 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                                · rcases e30 G with r3_6|b3_6
                                                  · exact Or.inl (fast9 158846230421520 1 5 4 7 6 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                                                  · exact Or.inr (fast10 186332934910465 0 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 186333991862305 0 1 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186094613574145 0 2 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 113913325944865 0 1 6 4 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 167144393437440 2 4 5 8 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11))
                                · exact Or.inr (fast10 57610409646625 0 1 11 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57682929713185 0 1 11 10 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e55 G with r7_11|b7_11
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 87962062198305 0 1 6 7 11 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                              · exact Or.inr (fast10 6005497334305 0 1 6 7 10 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                            · exact Or.inr (fast10 111276026563105 0 1 9 8 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (fast10 5722625059105 0 1 9 8 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 9004235725345 0 1 9 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 148640333404705 0 1 9 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · rcases e9 G with r0_11|b0_11
              · rcases e34 G with r3_10|b3_10
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 158330806359585 0 1 6 7 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 158846684255265 0 1 5 2 3 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 158845074035745 0 1 5 2 3 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 167495137784865 0 1 5 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 129744791438625 0 1 5 4 2 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_0 G r0_7))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 158331691099425 0 1 5 4 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 148668838838305 0 1 9 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 167632576730145 0 1 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 5941072824865 0 1 6 7 10 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 113902588529185 0 1 6 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148459895429665 0 1 6 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 241683569185 0 1 9 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 10121213512225 0 1 9 8 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 5125347684865 0 2 3 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 186043073953825 0 1 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e45 G with r5_9|b5_9
          · rcases e38 G with r4_8|b4_8
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 111081621561600 2 3 7 6 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
              · rcases e11 G with r1_3|b1_3
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150663163425825 0 1 3 2 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 105584348639265 0 1 3 7 6 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 106132946629665 0 1 3 2 4 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e1 G with r0_3|b0_3
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 123172239716385 0 1 3 7 6 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 r8_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74174093955105 0 1 10 11 4 8 9 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_0 G r0_3))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 443259850785 0 1 7 6 5 9 8 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 169548219615265 0 1 9 8 6 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 5722625059105 0 1 9 8 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 132668117550625 0 1 7 6 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e33 G with r3_9|b3_9
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 105584600294160 1 3 2 6 7 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                            · exact Or.inr (fast10 111274157999905 0 1 9 8 10 11 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 113456001402145 0 1 9 3 2 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 111276037046305 0 1 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · rcases e2 G with r0_4|b0_4
                  · rcases e52 G with r7_8|b7_8
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 32366810145 0 1 5 2 3 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 297967122465 0 1 5 9 8 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · exact Or.inr (fast10 9523922547745 0 1 3 2 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 95286114399265 0 1 3 2 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 95137972237345 0 1 3 2 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))
            · exact Or.inr (fast10 167351085763105 0 1 9 8 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · exact Or.inr (fast10 167333910088225 0 1 9 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
    · exact Or.inr (fast10 9523926741505 0 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_796 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (r4_11 : G.red 4 11) (b7_10 : G.blue 7 10) (r2_5 : G.red 2 5) (r3_4 : G.red 3 4) (b8_11 : G.blue 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e34 G with r3_10|b3_10
    · exact Or.inl (fast9 94560301903905 0 1 5 4 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
    · rcases e38 G with r4_8|b4_8
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 298654789665 0 1 5 9 8 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
        · exact Or.inr (fast10 9004235725345 0 1 9 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 9021411400225 0 1 9 8 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · rcases e29 G with r3_5|b3_5
    · rcases e20 G with r2_4|b2_4
      · rcases e32 G with r3_8|b3_8
        · rcases e45 G with r5_9|b5_9
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 92947982192640 3 7 6 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8))
            · rcases e3 G with r0_5|b0_5
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 74247109435425 0 1 10 11 4 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150929449377825 0 1 5 9 8 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 580954121505 0 1 6 7 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 57546522128640 2 4 11 10 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e35 G with r3_11|b3_11
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 123147856008225 0 1 5 2 3 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 14589380385 0 1 8 3 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 444934935585 0 1 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 111053227717665 0 1 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 509359445025 0 1 5 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e39 G with r4_9|b4_9
                                              · exact Or.inl (fast9 371786545185 0 1 5 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                                              · rcases e34 G with r3_10|b3_10
                                                · exact Or.inl (fast9 94560419346465 0 1 5 4 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                                                · exact Or.inr (fast10 132310813153825 0 1 6 4 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 10121213512225 0 1 9 8 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 111631619103265 0 1 6 7 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 146678552238625 0 1 6 7 10 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e47 G with r5_11|b5_11
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 70813681393920 2 3 4 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 129743187366945 0 1 7 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 589856535585 0 1 5 2 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 654281045025 0 1 5 2 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e44 G with r5_8|b5_8
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 70878105903360 2 3 4 11 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                                                · rcases e51 G with r6_11|b6_11
                                                  · exact Or.inl (fast9 123435620901120 2 3 8 9 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                                  · rcases e43 G with r5_7|b5_7
                                                    · rcases e11 G with r1_3|b1_3
                                                      · rcases e46 G with r5_10|b5_10
                                                        · rcases e9 G with r0_11|b0_11
                                                          · exact Or.inl (fast9 158331092547105 0 1 3 6 7 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                                          · rcases e16 G with r1_8|b1_8
                                                            · exact Or.inl (fast9 131954290083105 0 1 8 3 2 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                            · rcases e42 G with r5_6|b5_6
                                                              · rcases e52 G with r7_8|b7_8
                                                                · exact Or.inl (fast9 297973331745 0 1 3 9 8 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                                                                · rcases e53 G with r7_9|b7_9
                                                                  · exact Or.inl (fast9 362397841185 0 1 3 8 9 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                                                                  · rcases e26 G with r2_10|b2_10
                                                                    · exact Or.inl (fast9 148435488486945 0 1 3 6 7 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                                    · rcases e1 G with r0_3|b0_3
                                                                      · rcases e59 G with r9_11|b9_11
                                                                        · exact Or.inl (fast9 106068522120225 0 1 3 2 4 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                                                        · rcases e12 G with r1_4|b1_4
                                                                          · exact Or.inl (fast9 70370767099425 0 1 4 11 3 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                                                          · exact Or.inr (fast10 151141308631585 0 1 4 6 7 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                                                      · exact Or.inr (fast10 132311886637345 0 1 6 7 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                                              · rcases e39 G with r4_9|b4_9
                                                                · exact Or.inl (fast9 132302182428705 0 1 3 8 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                                · exact Or.inr (fast10 151078213845025 0 1 6 5 4 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 149160798257185 0 1 7 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 149161613734465 0 2 3 1 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 149161585672225 0 1 6 4 5 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 151351231578145 0 1 7 6 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 146678552238625 0 1 6 7 10 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 111631619103265 0 1 6 7 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 92868618236545 0 2 3 10 11 8 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 94783351593505 0 1 9 8 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e39 G with r4_9|b4_9
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 132302182428705 0 1 3 8 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                          · exact Or.inr (fast10 132313346224705 0 2 3 1 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 74103621356065 0 1 10 11 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 5723453327905 0 1 9 8 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 94783362629665 0 1 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e15 G with r1_7|b1_7
            · rcases e34 G with r3_10|b3_10
              · rcases e30 G with r3_6|b3_6
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150633905079585 0 1 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167127213437985 0 1 5 2 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 654281045025 0 1 5 2 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 40386200865 0 1 5 4 2 7 6 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 167376859758625 0 1 9 5 4 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                    · exact Or.inr (fast10 169841065787905 0 2 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 94783351593505 0 1 9 8 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 9004235725345 0 1 9 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 92866764931105 0 1 7 10 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e49 G with r6_9|b6_9
          · rcases e46 G with r5_10|b5_10
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 148778546438400 2 3 7 6 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
              · rcases e15 G with r1_7|b1_7
                · rcases e27 G with r2_11|b2_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150633905079585 0 1 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 11358450430465 0 2 3 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 167333910088225 0 1 9 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e5 G with r0_7|b0_7
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 483590034465 0 1 5 2 3 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 129982895790625 0 1 9 4 5 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 94784181501985 0 1 9 8 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 129984299571745 0 1 9 6 7 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 94783352146465 0 1 9 8 11 10 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
    · rcases e50 G with r6_10|b6_10
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 129743539679760 1 2 3 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
        · exact Or.inr (fast10 9523926741520 1 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 5721005988385 0 1 9 8 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_797 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (b4_11 : G.blue 4 11) (r3_5 : G.red 3 5) (r2_7 : G.red 2 7) (r3_6 : G.red 3 6) (r0_7 : G.red 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e40 G with r4_10|b4_10
    · exact Or.inl (fast9 111053093763105 0 1 5 4 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
    · rcases e52 G with r7_8|b7_8
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 95075815145505 0 1 5 3 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
        · rcases e39 G with r4_9|b4_9
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 105899133007905 0 1 5 4 9 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 371786545185 0 1 5 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 517867978785 0 1 6 3 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                · exact Or.inr (fast10 111566121114145 0 1 6 4 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e32 G with r3_8|b3_8
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 654817903905 0 1 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 298906052385 0 1 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 111568489562145 0 1 5 3 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 111053227706145 0 1 5 3 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 436344997665 0 1 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167127750296865 0 1 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 131969584484385 0 1 5 4 3 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 517915821345 0 1 5 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 75868855625505 0 1 5 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 113251999567905 0 1 5 4 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 111051901466640 1 5 4 7 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_1 G r1_6))
                                              · exact Or.inr (fast10 111276604260385 0 1 9 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 186333740204065 0 1 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 167333910088225 0 1 9 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                            · exact Or.inr (fast10 167568204892705 0 1 6 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 131943915078945 0 1 5 3 2 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · exact Or.inr (fast10 5722625055265 0 1 9 8 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 111274130709025 0 1 9 8 10 11 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e14 G with r1_6|b1_6
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 24028407585 0 1 5 4 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 131943915078945 0 1 5 3 2 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · exact Or.inr (fast10 9004235725345 0 1 9 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 9238530529825 0 1 6 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 132147658988065 0 1 9 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e14 G with r1_6|b1_6
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 517868639265 0 1 6 2 3 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · exact Or.inr (fast10 113490220390945 0 1 9 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 95073446697505 0 1 6 4 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e47 G with r5_11|b5_11
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 71023461422625 0 1 5 11 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e44 G with r5_8|b5_8
                  · rcases e1 G with r0_3|b0_3
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 105916312614945 0 1 5 8 9 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73694933194785 0 1 10 11 5 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 148452695642145 0 1 5 8 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150634438620705 0 1 5 4 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 148435415373345 0 1 5 4 7 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 105843302879265 0 1 8 9 3 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 132304591675425 0 1 5 8 9 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 113539759278625 0 1 8 9 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 11284898973985 0 1 8 9 4 5 7 6 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 111276311644705 0 1 9 8 10 11 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e14 G with r1_6|b1_6
                              · rcases e37 G with r4_7|b4_7
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 508151765025 0 1 5 4 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150634438620705 0 1 5 4 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 148435516035105 0 1 5 4 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 141107986993185 0 1 6 7 9 8 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 74219014953505 0 1 10 11 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 111276311644705 0 1 9 8 10 11 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · exact Or.inr (fast10 95137871206945 0 1 6 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 5723202652705 0 1 9 8 10 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111274147424545 0 1 9 8 10 11 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 75868822075425 0 1 5 11 10 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 132164890266145 0 1 9 8 5 4 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_0 G b0_2))
              · exact Or.inr (fast10 111274171566625 0 1 9 8 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
      · rcases e26 G with r2_10|b2_10
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 111053227717665 0 1 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 129744925377825 0 1 5 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · exact Or.inr (fast10 123370093414945 0 1 9 8 7 6 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
        · exact Or.inr (fast10 150857874606625 0 1 9 8 7 6 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · rcases e46 G with r5_10|b5_10
    · rcases e52 G with r7_8|b7_8
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 92361496492065 0 1 5 10 11 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
        · rcases e21 G with r2_5|b2_5
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 132376320549120 2 3 6 7 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
            · rcases e28 G with r3_4|b3_4
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 654817907745 0 1 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e44 G with r5_8|b5_8
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 517915825185 0 1 5 2 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 298775185185 0 1 4 9 8 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127650886945 0 1 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57177160054305 0 1 11 10 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 517816407585 0 1 4 5 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 129779152146465 0 1 4 5 3 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_0 G r0_7))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 7114886172705 0 1 4 5 3 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 32369755425 0 1 4 3 2 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e43 G with r5_7|b5_7
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 113252122182945 0 1 4 3 2 11 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_0 G r0_7))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 517818500385 0 1 4 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 76373285220865 0 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                          · exact Or.inr (fast10 105761867256865 0 1 9 2 3 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 517818500385 0 1 4 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 132147658988065 0 1 9 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 148641922980385 0 1 9 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148803504282145 0 1 4 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 140960949770785 0 1 9 8 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111274130709025 0 1 9 8 10 11 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 111274140109345 0 1 9 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
      · exact Or.inr (fast10 140962269993505 0 1 9 8 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 146458391583265 0 1 9 8 10 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_798 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (b1_9 : G.blue 1 9) (b4_11 : G.blue 4 11) (r3_5 : G.red 3 5) (r2_7 : G.red 2 7) (r3_6 : G.red 3 6) (b0_7 : G.blue 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e33 G with r3_9|b3_9
    · rcases e47 G with r5_11|b5_11
      · rcases e6 G with r0_8|b0_8
        · exact Or.inl (fast9 70958852370465 0 1 5 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e34 G with r3_10|b3_10
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 123371197374720 2 3 9 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
            · rcases e42 G with r5_6|b5_6
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 70988917147425 0 1 5 11 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 53366380066320 1 5 11 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150634824221985 0 1 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 111639679484160 2 7 6 3 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 150931176956160 2 3 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167127465084705 0 1 5 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 123517224034560 2 3 4 5 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 94560302675745 0 1 3 5 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 92938907427600 1 3 2 10 11 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                          · rcases e2 G with r0_4|b0_4
                                            · exact Or.inl (fast9 123146754143265 0 1 3 2 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e20 G with r2_4|b2_4
                                              · exact Or.inl (fast9 94558882375440 1 3 7 6 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) (r5_1 G r1_5))
                                              · rcases e35 G with r3_11|b3_11
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 131942841357345 0 1 5 2 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 92910721704720 1 3 2 10 11 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_1 G r1_5))
                                                    · exact Or.inr (fast10 186334555939585 0 3 2 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 169338833635105 0 1 8 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 150634823370000 1 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                                          · exact Or.inr (fast10 73704229111585 0 1 10 11 4 5 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 169347994104865 0 1 3 2 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 148435834520865 0 1 5 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 167333907678480 1 5 9 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                      · exact Or.inr (fast10 169338833761825 0 1 8 7 6 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 11221005198625 0 1 9 8 2 3 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 57198915384865 0 1 11 10 8 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 129968546252065 0 1 9 8 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e28 G with r3_4|b3_4
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150634824221985 0 1 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167127464232720 1 5 4 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e54 G with r7_10|b7_10
                            · rcases e27 G with r2_11|b2_11
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 52778295186465 0 1 11 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 158606567888400 1 5 4 9 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 158619452593680 1 5 8 9 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 148435834520865 0 1 5 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 150634824221985 0 1 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 158764592298000 1 5 6 7 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_1 G r1_11))
                                          · exact Or.inr (fast10 113492804042785 0 1 9 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 93059066394145 0 1 8 10 11 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 5722625055265 0 1 9 8 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57608404245025 0 1 11 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e1 G with r0_3|b0_3
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 94559949330465 0 1 5 6 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 10185638021665 0 1 8 9 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 132229163821345 0 1 8 9 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 10411879762465 0 1 7 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
              · exact Or.inr (fast10 111276856901665 0 1 9 8 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e44 G with r5_8|b5_8
            · rcases e25 G with r2_9|b2_9
              · rcases e53 G with r7_9|b7_9
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 111671418036480 2 3 5 4 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150634824221985 0 1 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 150978420552720 1 5 3 2 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158744007689505 0 1 5 3 2 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 509107782945 0 1 5 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 70958852501760 2 4 5 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8))
                              · exact Or.inr (fast10 5723732338465 0 1 9 8 10 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 7922755593505 0 1 9 8 2 3 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 132148711823905 0 1 9 7 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 129951366403105 0 1 9 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 132164739308065 0 1 9 8 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 130041560707585 0 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e28 G with r3_4|b3_4
    · rcases e25 G with r2_9|b2_9
      · rcases e46 G with r5_10|b5_10
        · rcases e32 G with r3_8|b3_8
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 590108182305 0 1 5 3 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e45 G with r5_9|b5_9
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 436093339425 0 1 5 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 57827982209280 2 7 11 10 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e11 G with r1_3|b1_3
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 92387299979520 2 4 5 10 11 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 5052579344640 2 4 5 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 433852008225 0 1 6 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 516814812705 0 1 3 6 7 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 167351913152545 0 1 9 8 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 146460364544545 0 1 9 8 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 146460375580705 0 1 9 8 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 148806272299585 0 2 3 1 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 111276026563105 0 1 9 8 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 57827982209280 2 7 11 10 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9))
                · exact Or.inr (fast10 150884185341985 0 1 9 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e15 G with r1_7|b1_7
            · rcases e45 G with r5_9|b5_9
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 590108182305 0 1 5 3 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e26 G with r2_10|b2_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 94783756338960 1 5 9 8 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_1 G r1_7))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167127465084705 0 1 5 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 444934079760 1 5 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 57520754292240 1 5 11 10 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
                            · exact Or.inr (fast10 130105985217025 0 2 3 8 9 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 148660243420705 0 1 9 8 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 113490220390945 0 1 9 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 113284930181665 0 1 7 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 146461226893345 0 1 9 8 10 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · rcases e26 G with r2_10|b2_10
        · rcases e47 G with r5_11|b5_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 75868318766625 0 1 5 11 10 2 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
            · exact Or.inr (fast10 130041560703745 0 3 2 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e44 G with r5_8|b5_8
          · rcases e47 G with r5_11|b5_11
            · rcases e15 G with r1_7|b1_7
              · rcases e33 G with r3_9|b3_9
                · rcases e34 G with r3_10|b3_10
                  · rcases e42 G with r5_6|b5_6
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 653648090145 0 1 7 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 589822981665 0 1 5 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 443195937825 0 1 7 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 95147001933840 1 7 6 5 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
                            · exact Or.inr (fast10 130032970761505 0 1 8 9 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 111259677033505 0 1 9 2 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 129951366403105 0 1 9 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 129951366399265 0 1 9 3 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 113903405435425 0 1 7 6 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (fast10 111259676050465 0 1 9 2 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 150856554383905 0 1 9 8 5 4 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
    · exact Or.inr (fast10 111274130709025 0 1 9 8 10 11 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_799 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (r5_8 : G.red 5 8) (r1_10 : G.red 1 10) (r6_9 : G.red 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · rcases e8 G with r0_10|b0_10
    · exact Or.inl (fast9 150908564865105 0 7 6 9 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e45 G with r5_9|b5_9
      · exact Or.inl (fast9 74150872154145 0 1 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
      · exact Or.inr (fast10 11584692171265 0 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
  · rcases e27 G with r2_11|b2_11
    · rcases e30 G with r3_6|b3_6
      · exact Or.inl (fast9 150920941823760 1 5 8 9 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
      · rcases e23 G with r2_7|b2_7
        · exact Or.inl (fast9 150922552411920 1 5 8 9 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e33 G with r3_9|b3_9
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 88549344179745 0 1 5 4 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e46 G with r5_10|b5_10
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 123368646285345 0 1 9 8 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 70852332971280 1 5 4 11 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 162062005205025 0 1 10 5 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e39 G with r4_9|b4_9
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 150929448068880 1 5 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 88510840469025 0 1 5 4 11 2 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 141098269370145 0 1 5 8 9 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 74148325385505 0 1 10 11 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 185853236442625 0 5 4 6 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 148460654973985 0 1 7 2 3 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 185852417570305 0 7 6 4 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186334019203585 0 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 662339802145 0 1 7 2 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 150929452511760 1 2 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                · exact Or.inr (fast10 9940006028065 0 1 2 3 7 6 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e9 G with r0_11|b0_11
            · rcases e46 G with r5_10|b5_10
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 158692435034145 0 1 5 8 9 6 7 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) r4_11 (r11_0 G r0_11))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 167488527532065 0 1 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e3 G with r0_5|b0_5
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 123368650593825 0 1 9 8 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 158765735411745 0 1 4 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 158763587930145 0 1 4 5 8 9 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 148730479706145 0 1 6 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · exact Or.inr (fast10 130041023967745 0 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 167570883761185 0 1 6 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                      · exact Or.inr (fast10 6895446864385 0 2 3 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 7178299873825 0 1 4 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 6896265736705 0 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e29 G with r3_5|b3_5
              · rcases e39 G with r4_9|b4_9
                · rcases e3 G with r0_5|b0_5
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 150856436705040 1 4 9 8 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                    · exact Or.inr (fast10 186334270677025 0 1 4 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186334272774145 0 5 4 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186334019203585 0 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186333453901825 0 7 6 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e45 G with r5_9|b5_9
      · rcases e7 G with r0_9|b0_9
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 95178491953185 0 1 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
          · rcases e29 G with r3_5|b3_5
            · rcases e55 G with r7_11|b7_11
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 74287104947745 0 1 10 11 7 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 150772514833680 1 9 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 74285895217185 0 1 10 11 4 5 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_6 r6_9 (r9_0 G r0_9))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 106186494246945 0 1 8 5 4 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 74184127414305 0 1 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                        · exact Or.inr (fast10 92372006958625 0 1 8 10 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e33 G with r3_9|b3_9
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 95176478721825 0 1 5 4 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 74285763098145 0 1 10 11 4 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 633377674785 0 1 8 5 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 150985287090960 1 8 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 150976764257040 1 3 2 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 113868311703585 0 1 3 5 4 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_0 G r0_9))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 74218772693025 0 1 10 11 4 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 74285761001505 0 1 10 11 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 74255696228385 0 1 10 11 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 76486793166945 0 5 4 11 10 1 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 74285761005345 0 1 10 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 150676921714465 0 1 7 6 4 5 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 150676855735585 0 1 7 3 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 74320120737825 0 1 10 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 111069878628865 0 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 74174094999585 0 1 10 11 4 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 94590900646945 0 1 3 2 11 10 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 6620568957985 0 1 3 2 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 74285761005345 0 1 10 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 92374704850465 0 1 8 10 11 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e14 G with r1_6|b1_6
                  · rcases e21 G with r2_5|b2_5
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 653966468385 0 1 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 106207083036705 0 1 6 7 4 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 74285895190305 0 1 10 11 4 5 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_6 r6_9 (r9_0 G r0_9))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 113868312425505 0 1 3 2 5 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_0 G r0_9))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 106205957010465 0 1 3 2 5 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167276095497585 0 9 8 5 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186116083167745 0 2 3 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 130041560184865 0 1 3 9 8 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 181644494905600 2 3 9 8 10 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11))
                    · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                  · exact Or.inr (fast10 167569273149985 0 1 6 7 3 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
            · rcases e6 G with r0_8|b0_8
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 88551072202785 0 1 5 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e25 G with r2_9|b2_9
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 150929452507920 1 3 2 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                    · exact Or.inr (fast10 167127751670305 0 1 3 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
              · exact Or.inr (fast10 150676635412225 0 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · rcases e21 G with r2_5|b2_5
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 150783421539600 1 9 8 5 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_1 G r1_10))
            · exact Or.inr (fast10 132667832292865 0 7 6 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 132667837515265 0 7 6 4 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 57611239555585 0 2 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_800 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (_r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (r5_8 : G.red 5 8) (r1_10 : G.red 1 10) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 123368646285345 0 1 9 8 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
    · rcases e9 G with r0_11|b0_11
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 158553018365985 0 1 9 8 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
        · rcases e46 G with r5_10|b5_10
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 162062005205025 0 1 10 5 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
            · rcases e55 G with r7_11|b7_11
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 123370944725025 0 1 9 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 115600462905360 1 9 8 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_1 G r1_10))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 115449316984080 1 7 6 3 2 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_1 G r1_10))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 88614360187920 1 7 6 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e47 G with r5_11|b5_11
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 115599053636880 1 9 8 3 2 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_1 G r1_10))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 165152352632865 0 1 9 8 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 165150087739425 0 1 9 8 5 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 167422932221985 0 1 7 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 167349112472865 0 1 9 8 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 74320121583120 1 4 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                                              · exact Or.inr (fast10 9239884175905 0 1 4 6 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 158763470522145 0 1 4 5 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                              · rcases e51 G with r6_11|b6_11
                                                · exact Or.inl (fast9 76519732281360 1 7 6 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                                · exact Or.inr (fast10 130039675429120 2 3 7 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                            · exact Or.inr (fast10 590461756705 0 1 4 5 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                        · rcases e12 G with r1_4|b1_4
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 76519983939600 1 6 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 148804561050145 0 1 6 7 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 95140404477985 0 1 4 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 158700173525025 0 1 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 71022425433360 1 6 7 11 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 7179478577665 0 2 3 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 9239895028225 0 2 3 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 158626838771745 0 1 7 9 8 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 8067073219105 0 1 6 7 9 8 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 6893481728545 0 1 6 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113902705979905 0 2 3 4 5 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                          · exact Or.inr (fast10 57610694851105 0 1 11 10 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e40 G with r4_10|b4_10
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 161653984622625 0 1 10 4 5 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e51 G with r6_11|b6_11
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 161655997857825 0 1 10 4 5 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 158553152189985 0 1 9 8 5 2 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_6 r6_11 (r11_0 G r0_11))
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 158555282867745 0 1 9 8 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 167349110994465 0 1 9 8 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e45 G with r5_9|b5_9
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 167349112472865 0 1 9 8 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e29 G with r3_5|b3_5
                                                · rcases e23 G with r2_7|b2_7
                                                  · exact Or.inl (fast9 158537850312225 0 1 9 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 80414680573200 1 9 8 11 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_1 G r1_10))
                                                    · exact Or.inr (fast10 130396180206625 0 1 7 2 3 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 589289585185 0 1 7 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 57197808097825 0 1 11 10 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 95138693028385 0 1 7 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 434674104865 0 1 7 6 8 9 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                        · exact Or.inr (fast10 7177763133985 0 1 7 6 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 129764728348705 0 1 7 6 8 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
              · rcases e14 G with r1_6|b1_6
                · rcases e21 G with r2_5|b2_5
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 158553020585505 0 1 9 8 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 148434126980385 0 1 6 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 148435200705825 0 1 6 7 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 158700173002785 0 1 6 7 9 8 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) r2_11 (r11_0 G r0_11))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e7 G with r0_9|b0_9
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 95210838295665 0 4 5 2 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 92373590252065 0 1 8 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 132668939579905 0 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 57610946509345 0 1 11 10 8 9 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 130041023967745 0 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 76374059065600 2 3 7 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e5 G with r0_7|b0_7
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 158699636654145 0 7 6 1 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 6893480745505 0 1 6 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 7179731218945 0 2 3 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · rcases e29 G with r3_5|b3_5
        · rcases e39 G with r4_9|b4_9
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 151066889368080 1 2 3 5 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
            · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186334019203585 0 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186332966367745 0 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e43 G with r5_7|b5_7
    · rcases e11 G with r1_3|b1_3
      · rcases e3 G with r0_5|b0_5
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 150634509050640 1 3 2 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e45 G with r5_9|b5_9
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 93011819504400 1 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 150993877017360 1 3 2 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e7 G with r0_9|b0_9
                  · rcases e19 G with r1_11|b1_11
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 53431126720545 0 1 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 57829141512225 0 1 11 10 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 74081902067745 0 1 10 11 4 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 74287456714785 0 1 10 11 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 93011819507745 0 1 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 151066889364240 1 3 2 5 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 74321732370465 0 1 10 11 4 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e33 G with r3_9|b3_9
                                        · rcases e9 G with r0_11|b0_11
                                          · rcases e53 G with r7_9|b7_9
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 167402531008545 0 1 3 9 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 158837610381345 0 1 6 7 5 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 74257575247905 0 1 10 11 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 9939685050145 0 1 6 7 4 5 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 130039675429120 2 3 7 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                          · exact Or.inr (fast10 186334307418625 0 2 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 111276288712960 2 3 9 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5))
                                    · exact Or.inr (fast10 8349588612385 0 1 4 5 2 3 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e9 G with r0_11|b0_11
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 158554463404065 0 1 9 8 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 167277789970545 0 9 8 5 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 167569021798945 0 1 7 6 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                              · exact Or.inr (fast10 186334019203585 0 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186333739229440 2 3 7 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e2 G with r0_4|b0_4
                      · rcases e46 G with r5_10|b5_10
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 148456675541025 0 1 6 7 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 148435418821665 0 1 3 2 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 148777674028065 0 1 3 2 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 148794904215585 0 1 6 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 148778798088225 0 1 6 7 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 111052980495120 1 3 2 4 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_1 G r1_6))
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e29 G with r3_5|b3_5
                                              · rcases e32 G with r3_8|b3_8
                                                · exact Or.inl (fast9 167486551437345 0 1 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e38 G with r4_8|b4_8
                                                  · exact Or.inl (fast9 167495139274785 0 1 3 5 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e55 G with r7_11|b7_11
                                                    · exact Or.inl (fast9 132166350077985 0 1 9 8 5 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                    · rcases e21 G with r2_5|b2_5
                                                      · rcases e34 G with r3_10|b3_10
                                                        · exact Or.inl (fast9 8797222958625 0 1 6 7 5 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                                        · exact Or.inr (fast10 93086554796545 0 2 3 10 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 132668942713345 0 2 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                            · rcases e12 G with r1_4|b1_4
                                              · rcases e21 G with r2_5|b2_5
                                                · rcases e38 G with r4_8|b4_8
                                                  · exact Or.inl (fast9 167495139271440 1 3 2 5 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_1 G r1_11))
                                                  · exact Or.inr (fast10 185969483741185 0 9 8 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186334559076865 0 2 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 185853553103905 0 1 4 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 57902467409185 0 1 11 10 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 105554246203425 0 1 6 7 5 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 148778798088225 0 1 6 7 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                              · rcases e10 G with r1_2|b1_2
                                                · exact Or.inl (fast9 158330835339105 0 4 5 7 6 1 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) (r6_1 G r1_6) r1_2 (r2_3 G) r3_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 9523385811745 0 1 2 3 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 185969517548545 0 9 8 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 76594417119745 0 2 3 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 57902467409185 0 1 11 10 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 132668123841025 0 2 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 9523107869185 0 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 132668369032705 0 4 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e37 G with r4_7|b4_7
          · rcases e35 G with r3_11|b3_11
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 654252057360 1 3 2 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e53 G with r7_9|b7_9
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 70959040376865 0 1 3 11 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 150677454284545 0 5 4 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 57610420683265 0 2 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 76373253763585 0 2 3 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 57610672341505 0 2 11 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 167569306696225 0 1 3 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
    · exact Or.inr (fast10 186333771669760 2 3 7 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_801 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (r5_8 : G.red 5 8) (b1_10 : G.blue 1 10) (r6_9 : G.red 6 9) (r5_11 : G.red 5 11) (r4_9 : G.red 4 9) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 132304592044065 0 1 5 8 9 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
  · rcases e4 G with r0_6|b0_6
    · exact Or.inl (fast9 113458160074785 0 1 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
    · rcases e21 G with r2_5|b2_5
      · rcases e35 G with r3_11|b3_11
        · exact Or.inl (fast9 95178490659600 1 5 2 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
        · rcases e25 G with r2_9|b2_9
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 57794524903440 1 5 11 10 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_1 G r1_9))
            · rcases e38 G with r4_8|b4_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151002463798305 0 1 5 2 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 111703512007440 1 5 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 76486507956240 1 5 4 11 10 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_1 G r1_9))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 113539761373200 1 5 8 9 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167471347663905 0 1 5 2 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 129949949763840 2 3 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 129949949755425 0 1 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 3659457455905 0 1 10 8 9 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 113905267397665 0 1 6 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                    · exact Or.inr (fast10 3659453143585 0 1 10 8 9 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 95178491953680 1 2 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
                · exact Or.inr (fast10 94590900650785 0 1 2 3 11 10 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 76520867692560 1 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
            · exact Or.inr (fast10 74185510508065 0 1 10 11 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · rcases e35 G with r3_11|b3_11
        · rcases e33 G with r3_9|b3_9
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 70989235050000 1 5 4 11 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_1 G r1_9))
            · rcases e38 G with r4_8|b4_8
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 95187082874880 3 8 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_3 G r3_9))
                · exact Or.inr (fast10 3318557988385 0 1 10 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 3318305097505 0 1 10 8 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 3659488913185 0 1 10 8 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_802 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (r5_8 : G.red 5 8) (b1_10 : G.blue 1 10) (r6_9 : G.red 6 9) (r5_11 : G.red 5 11) (r4_9 : G.red 4 9) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e26 G with r2_10|b2_10
    · rcases e23 G with r2_7|b2_7
      · exact Or.inl (fast9 76486793168400 1 5 4 11 10 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) r6_9 (r9_1 G r1_9))
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 113455861635105 0 1 9 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167469368239905 0 1 5 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e45 G with r5_9|b5_9
            · rcases e38 G with r4_8|b4_8
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 93011819504400 1 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 129948540486945 0 1 9 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 185818876704385 0 5 4 6 7 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e42 G with r5_6|b5_6
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 167400731535120 1 5 4 9 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 167470239344400 1 5 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                      · exact Or.inr (fast10 3317734677025 0 1 10 8 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 3317986339105 0 1 10 8 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 57198344841505 0 1 11 10 8 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 3661869025825 0 1 10 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
    · rcases e8 G with r0_10|b0_10
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 150908564865105 0 7 6 9 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 151045413491745 0 1 5 2 3 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e35 G with r3_11|b3_11
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 151002463629345 0 1 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 3318557988385 0 1 10 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e3 G with r0_5|b0_5
        · rcases e50 G with r6_10|b6_10
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 57794776565520 1 5 11 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_1 G r1_9))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 113458411733025 0 1 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 113540013031440 1 5 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                · rcases e45 G with r5_9|b5_9
                  · rcases e38 G with r4_8|b4_8
                    · rcases e29 G with r3_5|b3_5
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 148640338298145 0 1 9 3 2 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 111256909416225 0 1 9 6 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 132302327119905 0 1 5 8 9 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 94766433042465 0 1 9 4 11 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                              · exact Or.inr (fast10 73669334885665 0 1 10 11 2 3 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57617080123425 0 1 11 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 57177447884065 0 1 11 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 148777777251105 0 1 2 3 9 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 111256909412385 0 1 9 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 129949698097185 0 1 9 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 11585511031585 0 1 2 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 148460712335905 0 1 7 6 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 10411879762465 0 1 7 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
          · rcases e55 G with r7_11|b7_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 141083074904865 0 1 2 3 9 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 88551072202785 0 1 5 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e45 G with r5_9|b5_9
                  · rcases e46 G with r5_10|b5_10
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 140945635951905 0 1 9 3 2 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 123508381581345 0 1 5 8 9 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 123353081333025 0 1 9 3 2 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 88512417533985 0 1 5 4 11 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 94764168149025 0 1 9 4 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 88541884710945 0 1 6 7 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 123353165217825 0 1 9 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 53210359560225 0 1 11 4 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                                            · rcases e53 G with r7_9|b7_9
                                              · rcases e25 G with r2_9|b2_9
                                                · rcases e11 G with r1_3|b1_3
                                                  · exact Or.inl (fast9 132285002560545 0 1 3 2 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                  · rcases e5 G with r0_7|b0_7
                                                    · exact Or.inl (fast9 92941216776225 0 1 5 10 11 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                    · rcases e7 G with r0_9|b0_9
                                                      · rcases e15 G with r1_7|b1_7
                                                        · exact Or.inl (fast9 132285874962465 0 1 7 6 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                        · rcases e42 G with r5_6|b5_6
                                                          · exact Or.inl (fast9 106207364186145 0 1 5 6 7 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                          · rcases e20 G with r2_4|b2_4
                                                            · exact Or.inl (fast9 92977455597345 0 1 5 10 11 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                            · exact Or.inr (fast10 9940825879585 0 1 3 2 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 132668402446945 0 2 3 7 6 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 57838009341985 0 1 11 10 3 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 57838294557985 0 1 11 10 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 149096937571105 0 1 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 141100254953505 0 1 4 8 9 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 9940572005665 0 1 4 5 2 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 9940824900385 0 1 2 3 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 123353081333025 0 1 9 3 2 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 105760693450785 0 1 9 6 7 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                              · exact Or.inr (fast10 3342902847265 0 1 10 6 7 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 94602963534625 0 1 2 3 11 10 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 9940006028065 0 1 2 3 7 6 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e16 G with r1_8|b1_8
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 130030144868385 0 1 8 9 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 496475596065 0 1 8 5 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e38 G with r4_8|b4_8
                        · rcases e23 G with r2_7|b2_7
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 345899296545 0 1 5 4 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 345580541985 0 1 5 4 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 289466779425 0 1 8 9 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 141107737853985 0 1 7 6 9 8 4 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158772059722785 0 1 5 2 3 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 92938800893985 0 1 5 10 11 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 123433075103265 0 1 8 9 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 57763020568080 1 4 11 10 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                                        · rcases e42 G with r5_6|b5_6
                                          · rcases e53 G with r7_9|b7_9
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 427224486945 0 1 8 2 3 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 185853234341665 0 1 4 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 9239884179745 0 1 4 6 7 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 185819164018465 0 1 4 5 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 105840888870945 0 1 8 9 4 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                                    · exact Or.inr (fast10 183619320911905 0 1 7 6 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 185818411389985 0 1 7 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 113812342935585 0 1 8 5 4 11 10 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_0 G r0_3))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 130098864341025 0 1 8 3 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 73703082138145 0 1 10 11 7 6 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57198344837665 0 1 11 10 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 3597152983585 0 1 10 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 11584692171265 0 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e14 G with r1_6|b1_6
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 482170397985 0 1 6 7 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 123490033754145 0 1 6 7 9 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 3661050153505 0 1 10 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169326994028065 0 1 6 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 73669017098785 0 1 10 11 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e45 G with r5_9|b5_9
                · rcases e28 G with r3_4|b3_4
                  · rcases e21 G with r2_5|b2_5
                    · rcases e46 G with r5_10|b5_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 207577708065 0 1 9 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 483590034465 0 1 5 2 3 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 344479660065 0 1 7 6 9 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_5 (r5_0 G r0_5))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158772059722785 0 1 5 2 3 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 132147563615265 0 1 9 2 3 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 186107241194785 0 1 8 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 185818411389985 0 1 7 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167331933476385 0 1 9 4 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 185832044787745 0 1 8 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 4413202012705 0 1 8 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92373599652385 0 1 8 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 92373590252065 0 1 8 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 290033408545 0 1 8 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e24 G with r2_8|b2_8
          · rcases e19 G with r1_11|b1_11
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 167422122489360 1 5 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 53420808767265 0 1 11 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 9523354101505 0 5 4 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57176629011745 0 1 11 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 3317739119905 0 1 10 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · rcases e3 G with r0_5|b0_5
    · rcases e38 G with r4_8|b4_8
      · rcases e12 G with r1_4|b1_4
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 148794957299745 0 1 4 8 9 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 141100254953505 0 1 4 8 9 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
            · rcases e21 G with r2_5|b2_5
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 94764168149025 0 1 9 4 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                · rcases e29 G with r3_5|b3_5
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 362766600225 0 1 4 8 9 6 7 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 94764168152865 0 1 9 4 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e2 G with r0_4|b0_4
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 88470290890785 0 1 4 5 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 105849478678305 0 1 4 9 8 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 132237808238625 0 1 6 9 8 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 167569273149985 0 1 6 7 3 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 6896265736705 0 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 3661611296545 0 1 10 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 109432881060385 0 1 10 6 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
        · exact Or.inr (fast10 7178299873825 0 1 4 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 3879513528865 0 1 10 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 3661336502305 0 1 10 8 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_803 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (r5_8 : G.red 5 8) (b1_10 : G.blue 1 10) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e27 G with r2_11|b2_11
    · rcases e39 G with r4_9|b4_9
      · rcases e57 G with r8_11|b8_11
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 123514672945185 0 1 5 4 9 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 106132940604705 0 1 5 3 2 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e20 G with r2_4|b2_4
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150993873798945 0 1 5 8 9 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e46 G with r5_10|b5_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 158845074031905 0 1 5 3 2 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 363079272225 0 1 5 8 9 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 123517088827425 0 1 5 4 9 8 11 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_2 G r2_11) r2_7 (r7_0 G r0_7))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 105851769784080 1 5 4 9 8 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_1 G r1_6))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e25 G with r2_9|b2_9
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 88615495414800 1 5 3 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 70988664633360 1 5 4 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_1 G r1_9))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 148747608982305 0 1 2 9 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 130395212624400 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 123799836045840 1 2 3 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                              · exact Or.inr (fast10 3659420703265 0 1 10 8 9 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 150677174505505 0 1 6 7 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 130040922675745 0 1 6 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 130395212620560 1 3 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 186334304023585 0 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 9239642386945 0 2 3 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 3661292538145 0 1 10 8 9 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
        · exact Or.inr (fast10 74103335721505 0 1 10 11 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 3661577493025 0 1 10 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e9 G with r0_11|b0_11
      · rcases e39 G with r4_9|b4_9
        · rcases e6 G with r0_8|b0_8
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 167331931383585 0 1 9 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e43 G with r5_7|b5_7
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 167333659410465 0 1 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e11 G with r1_3|b1_3
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 158836484228385 0 1 5 3 2 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 111639089590305 0 1 3 5 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e1 G with r0_3|b0_3
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 158331376776225 0 1 3 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 589759460385 0 1 3 2 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 92809957158945 0 1 3 10 11 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 589540319265 0 1 6 7 5 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 123735328960545 0 1 3 4 5 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 186033631617280 2 8 9 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 3814036187425 0 1 10 5 4 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 184272155910400 2 3 7 6 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                  · exact Or.inr (fast10 167569306696225 0 1 3 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 186333771669760 2 3 7 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 74330717316385 0 1 10 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 3661577493025 0 1 10 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 179583152326945 0 1 10 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 3659421686305 0 1 10 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_804 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (b5_8 : G.blue 5 8) (r0_11 : G.red 0 11) (r2_9 : G.red 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e34 G with r3_10|b3_10
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 162070591456545 0 1 10 3 2 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 162040534025505 0 1 10 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 76454715156240 1 5 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
          · exact Or.inr (fast10 290033408545 0 1 8 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e15 G with r1_7|b1_7
      · rcases e7 G with r0_9|b0_9
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 167264900891505 0 9 2 3 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 158481415405665 0 9 8 6 7 1 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_11 (r11_0 G r0_11))
            · rcases e53 G with r7_9|b7_9
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 158605365503265 0 1 7 9 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                · rcases e16 G with r1_8|b1_8
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 158618887913505 0 1 8 9 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 95178743611425 0 1 5 4 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 167263213011825 0 9 2 3 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e14 G with r1_6|b1_6
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 88513105389345 0 1 5 4 11 3 2 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 158764061163585 0 7 6 1 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150856974925905 0 7 9 8 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 r7_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 11584692171265 0 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 88513105389345 0 1 5 4 11 3 2 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 148459895429665 0 1 6 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 9238530529825 0 1 6 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e45 G with r5_9|b5_9
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 158605998327585 0 1 5 9 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 70852079212065 0 1 4 11 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 123422733657360 1 4 5 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                                        · exact Or.inr (fast10 148462680420865 0 2 3 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 6621384374305 0 1 4 5 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 9241315521025 0 2 3 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 75894915346945 0 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57196220488225 0 1 11 10 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e54 G with r7_10|b7_10
                      · rcases e47 G with r5_11|b5_11
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 88580278351905 0 1 7 6 11 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 158765482770465 0 1 5 4 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 158744007935265 0 1 5 4 2 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 109471292915745 0 1 10 7 6 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 290033408545 0 1 8 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 131954354002465 0 1 8 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 8810962197025 0 1 8 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 131954385459745 0 1 8 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e3 G with r0_5|b0_5
                · rcases e16 G with r1_8|b1_8
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 158617445098785 0 1 8 9 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 167538086593905 0 5 4 3 2 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 151066886997825 0 5 4 1 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 435809393185 0 1 4 5 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 11585511043585 0 2 3 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e46 G with r5_10|b5_10
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 92977455593505 0 1 5 10 11 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 88615748370465 0 1 5 4 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 162135019948065 0 1 10 5 4 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_0 G r0_11))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 158699046008865 0 1 4 5 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 158675289441825 0 1 4 5 9 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 76484784125985 0 1 4 11 10 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 435809393185 0 1 4 5 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 427220572705 0 1 8 4 5 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 167414973102625 0 1 8 9 7 6 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 4413202012705 0 1 8 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 131954385459745 0 1 8 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 4833862562305 0 2 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e51 G with r6_11|b6_11
          · rcases e46 G with r5_10|b5_10
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 70987813320720 1 7 6 11 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_1 G r1_9))
              · rcases e54 G with r7_10|b7_10
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 167333905585185 0 1 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 165151432507425 0 1 9 8 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 167424099877665 0 1 2 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 167331933606945 0 1 9 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 167422127899425 0 1 2 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 78067029062160 1 2 3 11 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 80266620383760 1 2 3 11 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_1 G r1_10))
                                    · exact Or.inr (fast10 9523641413665 0 1 4 5 6 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 123352913544225 0 1 9 2 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 127750960054305 0 1 9 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 57546815054080 2 3 11 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                                  · exact Or.inr (fast10 75894096474625 0 2 3 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 57902719455265 0 1 11 10 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 728120050465 0 1 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 9523926741505 0 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 9523107869185 0 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 93084935729665 0 2 3 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 8827036867105 0 1 7 6 4 5 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 3317985352225 0 1 10 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_805 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r4_11 : G.red 4 11) (b5_8 : G.blue 5 8) (r0_11 : G.red 0 11) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e11 G with r1_3|b1_3
    · rcases e51 G with r6_11|b6_11
      · rcases e59 G with r9_11|b9_11
        · rcases e18 G with r1_10|b1_10
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 80635983233040 1 5 4 11 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_1 G r1_10))
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 115811763102480 1 3 2 8 9 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_1 G r1_10))
              · rcases e46 G with r5_10|b5_10
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 164928094221345 0 1 3 2 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 165151432507425 0 1 9 8 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 129743791334160 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 78273187479585 0 1 9 11 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e14 G with r1_6|b1_6
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 115811765387280 1 5 4 8 9 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_1 G r1_10))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 165287529295905 0 1 3 8 9 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 164240681336865 0 1 6 7 10 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 78655432884240 1 5 4 11 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                      · exact Or.inr (fast10 564060120865 0 1 8 6 7 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 78067630678800 1 3 2 11 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                  · exact Or.inr (fast10 186398164721920 2 3 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                            · exact Or.inr (fast10 516530263585 0 1 6 7 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 57198378645025 0 1 11 10 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · rcases e7 G with r0_9|b0_9
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 88615748370465 0 1 5 4 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 123799580193825 0 1 3 2 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 149054239552545 0 1 3 2 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e14 G with r1_6|b1_6
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 111704633966625 0 1 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 146855249851425 0 1 3 2 10 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 123798142989345 0 1 3 2 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 123798140773665 0 1 5 4 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 95178491953185 0 1 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                            · rcases e27 G with r2_11|b2_11
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e30 G with r3_6|b3_6
                                                  · exact Or.inl (fast9 130396616405025 0 1 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e2 G with r0_4|b0_4
                                                    · exact Or.inl (fast9 123798140638785 0 4 5 1 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 9239642386945 0 2 3 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 11438665511425 0 2 3 7 6 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_0 G b0_10))
                                              · exact Or.inr (fast10 186187713552640 2 3 7 6 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                                      · exact Or.inr (fast10 4413202012705 0 1 8 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 57902724686080 2 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 123798140638785 0 4 5 1 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 109471292915745 0 1 10 7 6 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 444584991265 0 1 6 4 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 9239608821025 0 1 6 7 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 149160798265600 2 3 7 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 9523107869185 0 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 3317985352225 0 1 10 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 167843906003200 2 3 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
      · rcases e43 G with r5_7|b5_7
        · rcases e2 G with r0_4|b0_4
          · rcases e18 G with r1_10|b1_10
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 158331376776225 0 1 3 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 158554715062305 0 1 9 8 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 167127750430785 0 4 5 1 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 95178491953185 0 1 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 95212717473825 0 1 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e19 G with r1_11|b1_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 167349105878385 0 4 9 8 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 130362190083105 0 1 3 2 7 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 167415415898145 0 1 8 9 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 76486396096545 0 1 3 11 10 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 6117651919905 0 1 3 2 10 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 150922550344225 0 1 8 9 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57196220488225 0 1 11 10 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 95276140929280 2 3 7 6 11 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 148435686212385 0 1 2 3 5 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · exact Or.inr (fast10 727301178145 0 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 132667350004225 0 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 3317985352225 0 1 10 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 113285225132545 0 2 3 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 132668155306240 2 3 7 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
    · exact Or.inr (fast10 654000405025 0 1 3 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
  · rcases e18 G with r1_10|b1_10
    · rcases e35 G with r3_11|b3_11
      · rcases e7 G with r0_9|b0_9
        · rcases e51 G with r6_11|b6_11
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 88613768685345 0 1 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e3 G with r0_5|b0_5
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 88615748370465 0 1 5 4 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 123146755126305 0 1 3 2 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 76519139668065 0 5 4 11 10 1 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10) r1_3 r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 70988922826785 0 1 3 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 74285763221025 0 1 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 106171684303905 0 1 3 2 6 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 158764346376225 0 1 7 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 88541633052705 0 1 7 6 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 150772263419985 0 9 5 4 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e57 G with r8_11|b8_11
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 70804836647025 0 5 4 11 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 436379813665 0 1 4 5 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 113273324411425 0 1 4 5 8 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 71023275999345 0 5 4 11 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 88580286342945 0 1 7 6 11 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 11010558084385 0 1 8 3 2 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169339295061025 0 1 8 2 3 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 111669158556705 0 1 3 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · rcases e27 G with r2_11|b2_11
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 88540760650785 0 1 3 2 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                            · rcases e8 G with r0_10|b0_10
                                              · rcases e46 G with r5_10|b5_10
                                                · exact Or.inl (fast9 115654888211745 0 1 9 3 2 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                · exact Or.inr (fast10 7731820206625 0 1 7 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 11026060118305 0 1 7 6 4 5 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 167156711229985 0 1 7 6 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 113284868250145 0 1 7 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57210314332705 0 1 11 10 7 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e57 G with r8_11|b8_11
                            · rcases e15 G with r1_7|b1_7
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 123798140773665 0 1 5 4 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 123146184713505 0 1 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 123799582474305 0 5 4 1 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 371670088225 0 1 4 5 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 11584692171265 0 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 76568120008960 2 3 8 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
                          · exact Or.inr (fast10 57214711040545 0 1 11 10 7 6 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_0 G b0_2))
                  · exact Or.inr (fast10 654000405025 0 1 3 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e33 G with r3_9|b3_9
                · rcases e10 G with r1_2|b1_2
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 158701054870305 0 1 2 3 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150770538722385 0 9 3 2 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 11584938403585 0 5 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 6895446852385 0 1 2 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 6895446864385 0 2 3 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 93085741031680 2 3 7 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
        · rcases e19 G with r1_11|b1_11
          · rcases e29 G with r3_5|b3_5
            · rcases e51 G with r6_11|b6_11
              · rcases e10 G with r1_2|b1_2
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 158331693318945 0 1 2 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 158553020589345 0 1 9 8 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 158330806363425 0 1 6 7 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 158909500637985 0 1 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 115810345877520 1 6 7 8 9 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_1 G r1_10))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 106206073270800 1 2 3 5 4 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 150856438075425 0 1 9 8 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e15 G with r1_7|b1_7
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 150633150108705 0 1 6 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e6 G with r0_8|b0_8
                                              · exact Or.inl (fast9 123733718483745 0 1 2 3 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 97857415706145 0 1 7 6 11 2 3 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_10 (r10_0 G r0_10))
                                                · exact Or.inr (fast10 57901905805825 0 2 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 132668325179905 0 2 3 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 718138607905 0 1 7 6 4 5 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 106173861016080 1 2 3 5 4 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 128196189499920 1 2 3 10 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 5125347684865 0 2 3 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 169360315789825 0 2 3 7 6 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 132668325179905 0 2 3 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 167843906003200 2 3 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e47 G with r5_11|b5_11
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 123147859084065 0 1 2 3 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 509546371105 0 1 6 4 5 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                            · exact Or.inr (fast10 113251901020705 0 1 6 4 5 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 653966858785 0 1 6 7 3 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (fast10 9523107869185 0 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 727301178145 0 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 93085741031680 2 3 7 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 9523926741505 0 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 57901905805345 0 1 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 57901905813760 2 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
    · exact Or.inr (fast10 3952535276065 0 1 10 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_806 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (r1_8 : G.red 1 8) (r0_11 : G.red 0 11) (r6_9 : G.red 6 9) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · exact Or.inl (fast9 167264337068145 0 9 6 7 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e33 G with r3_9|b3_9
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 167263213007985 0 9 3 2 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e6 G with r0_8|b0_8
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 167341931364465 0 8 9 6 7 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e25 G with r2_9|b2_9
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 167340522422385 0 8 9 3 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e14 G with r1_6|b1_6
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 167341958628465 0 8 9 2 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 167340589645905 0 8 9 6 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 111670273800225 0 1 6 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 167342499692625 0 8 9 5 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 167340522099825 0 8 9 2 3 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e15 G with r1_7|b1_7
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 167342210286705 0 8 9 2 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 167340616471665 0 8 9 2 3 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 167470237247265 0 1 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 167469368243745 0 1 5 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e11 G with r1_3|b1_3
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 92947444334625 0 1 6 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e12 G with r1_4|b1_4
                                                · exact Or.inl (fast9 158544431633505 0 8 9 2 3 1 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 75868290652705 0 1 4 11 10 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 113252000676385 0 1 3 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                          · rcases e11 G with r1_3|b1_3
                                            · rcases e53 G with r7_9|b7_9
                                              · rcases e12 G with r1_4|b1_4
                                                · rcases e46 G with r5_10|b5_10
                                                  · exact Or.inl (fast9 167469372552225 0 1 3 2 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e50 G with r6_10|b6_10
                                                    · exact Or.inl (fast9 167471092872225 0 1 3 2 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                    · rcases e59 G with r9_11|b9_11
                                                      · rcases e21 G with r2_5|b2_5
                                                        · exact Or.inl (fast9 167340521423985 0 8 9 2 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_1 G r1_4) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e42 G with r5_6|b5_6
                                                          · exact Or.inl (fast9 167340621955185 0 8 9 4 5 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e58 G with r9_10|b9_10
                                                            · rcases e4 G with r0_6|b0_6
                                                              · exact Or.inl (fast9 167607642641985 0 6 7 1 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                                              · rcases e10 G with r1_2|b1_2
                                                                · rcases e32 G with r3_8|b3_8
                                                                  · rcases e27 G with r2_11|b2_11
                                                                    · exact Or.inl (fast9 158699046008865 0 1 4 5 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                                    · rcases e52 G with r7_8|b7_8
                                                                      · exact Or.inl (fast9 158902633120545 0 1 2 3 8 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                                                                      · exact Or.inr (fast10 113286646608385 0 2 3 4 5 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                                  · exact Or.inr (fast10 111070446825985 0 2 3 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                                                · exact Or.inr (fast10 131943985660705 0 1 2 3 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                                            · rcases e24 G with r2_8|b2_8
                                                              · rcases e57 G with r8_11|b8_11
                                                                · exact Or.inl (fast9 158707635939105 0 1 4 5 9 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
                                                                · exact Or.inr (fast10 97266669134080 2 3 4 5 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                                                              · exact Or.inr (fast10 132604236079360 2 3 4 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                                      · exact Or.inr (fast10 97202244624640 2 3 4 5 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                                                · exact Or.inr (fast10 94560554547745 0 1 4 5 11 10 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 95140408664320 2 3 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                                            · exact Or.inr (fast10 113252001659425 0 1 3 4 5 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 88550213187105 0 1 7 6 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 148806275703040 2 3 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                                        · exact Or.inr (fast10 186334022344960 2 3 5 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                · exact Or.inr (fast10 76375700742400 2 3 4 11 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_2 G b2_6))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 74118334547745 0 1 10 11 6 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 94558881290785 0 1 7 6 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 113284867267105 0 1 7 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57176593111585 0 1 11 10 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e32 G with r3_8|b3_8
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 158757141103905 0 1 8 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 167482257457185 0 1 8 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 95138945239585 0 1 6 7 11 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113285181839905 0 1 6 7 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e15 G with r1_7|b1_7
              · rcases e51 G with r6_11|b6_11
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 158619450496545 0 1 8 9 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 167470237247265 0 1 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 111639205773345 0 1 5 4 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 589288599585 0 1 7 6 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 589288207905 0 1 7 6 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 111639205642305 0 4 5 1 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 158699922849825 0 1 7 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 106142404472865 0 1 7 6 5 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 132668656410880 2 5 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                            · exact Or.inr (fast10 132668660588800 2 3 4 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                      · exact Or.inr (fast10 132668122865920 2 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 132668155306240 2 3 7 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
              · exact Or.inr (fast10 113903342520865 0 1 7 5 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · rcases e47 G with r5_11|b5_11
          · rcases e42 G with r5_6|b5_6
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 158537569289505 0 1 9 3 2 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
              · rcases e58 G with r9_10|b9_10
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 167606874039585 0 1 5 6 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 158627763597345 0 1 3 9 8 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 111669291267105 0 1 3 2 10 11 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_6 r6_9 (r9_0 G r0_9))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 95178492751905 0 1 3 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 132561569329185 0 1 3 5 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 132559875036705 0 1 4 5 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 167606909682465 0 1 2 3 5 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 150677485994785 0 1 2 3 7 6 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 167608502464545 0 1 3 5 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 76529874990625 0 1 4 11 10 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e12 G with r1_4|b1_4
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 158742079567905 0 1 4 5 6 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 111328109801505 0 1 3 9 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 150676636652545 0 7 6 2 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 158626169106465 0 1 3 9 8 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 167606909939745 0 1 3 4 5 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 167606909678625 0 1 3 2 5 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 88581676741665 0 1 3 2 11 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 150677452187425 0 1 4 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 663694300705 0 1 4 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 150677770949665 0 1 4 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 150676854756385 0 1 7 2 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 150677737649185 0 1 3 2 6 7 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 132603978330625 0 2 3 7 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 150677207069185 0 2 3 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · exact Or.inr (fast10 150677208052225 0 2 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
    · rcases e5 G with r0_7|b0_7
      · rcases e3 G with r0_5|b0_5
        · rcases e15 G with r1_7|b1_7
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 4907405082705 0 5 4 10 1 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_1 G r1_10) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
            · rcases e14 G with r1_6|b1_6
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 167486647631985 0 5 4 8 9 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e19 G with r1_11|b1_11
                  · rcases e28 G with r3_4|b3_4
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 296413066785 0 1 6 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 620491986465 0 1 5 4 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 287856686625 0 1 8 9 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 57683963019345 0 5 11 10 1 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 111276855927040 2 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 296413062945 0 1 6 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 6599622218865 0 5 4 2 3 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 287856682785 0 1 8 9 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 105555668718705 0 5 4 2 3 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_1 G r1_11) r1_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 509359686945 0 1 5 4 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 167400701298465 0 1 6 9 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 57683963019345 0 5 11 10 1 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 169541242405120 2 8 9 3 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 94560552420465 0 5 4 2 11 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 186333991870720 2 3 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 57683963019345 0 5 11 10 1 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 167413614147105 0 1 8 9 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 653994784305 0 5 1 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 654531638385 0 5 3 2 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 436344129345 0 5 4 1 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 132668123848960 2 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                              · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 111276604268800 2 3 9 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                  · exact Or.inr (fast10 57198344837665 0 1 11 10 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95137871206945 0 1 6 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 95138626181665 0 1 7 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · rcases e55 G with r7_11|b7_11
          · rcases e10 G with r1_2|b1_2
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 111671166369825 0 1 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
              · rcases e48 G with r6_8|b6_8
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 111671162979105 0 1 2 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 158765731037985 0 1 2 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 158765734428705 0 1 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 88615493321505 0 1 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 148780187123745 0 1 5 4 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e15 G with r1_7|b1_7
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 158765734297665 0 4 5 1 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 158765731029825 0 3 2 1 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e53 G with r7_9|b7_9
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 158838711927585 0 1 2 3 6 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 148797363585825 0 1 2 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 148732942221345 0 1 5 9 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 76448639484705 0 1 2 11 10 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 186333991870720 2 3 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                        · exact Or.inr (fast10 148804521767425 0 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 57198103846945 0 1 11 10 8 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 148804253335585 0 1 7 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 6895698522625 0 2 3 9 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 95137871206945 0 1 6 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148461008269825 0 2 3 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 148803448029985 0 1 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 130040883393025 0 2 3 9 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 130041560707585 0 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_807 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (r1_8 : G.red 1 8) (r0_11 : G.red 0 11) (r6_9 : G.red 6 9) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e39 G with r4_9|b4_9
    · rcases e54 G with r7_10|b7_10
      · exact Or.inl (fast9 167471347925025 0 1 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e33 G with r3_9|b3_9
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 167469368239905 0 1 5 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e44 G with r5_8|b5_8
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 633058920225 0 1 8 5 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 158757145608225 0 1 8 5 4 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e29 G with r3_5|b3_5
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 158754880714785 0 1 8 5 4 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 167550973734945 0 1 8 5 4 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 167551091146785 0 1 8 5 4 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 167413537001505 0 1 8 9 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e46 G with r5_10|b5_10
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 167332033873185 0 1 9 3 2 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 167550976545825 0 1 8 2 3 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 167414980411425 0 1 8 9 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 74257669622305 0 1 10 11 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 158673375889185 0 1 5 4 9 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 158618887421985 0 1 8 9 7 6 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_11 (r11_0 G r0_11))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 158617443862305 0 1 8 9 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 3661050153505 0 1 10 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 144038007511585 0 1 10 5 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 108853675509025 0 1 10 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 3661869025825 0 1 10 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 3317985352225 0 1 10 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e21 G with r2_5|b2_5
          · rcases e38 G with r4_8|b4_8
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 167138657859105 0 1 8 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e5 G with r0_7|b0_7
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 15440573985 0 1 8 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 158765734428705 0 1 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 167422714708065 0 7 6 9 8 1 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8) r1_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 108853668977185 0 1 10 5 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 130041560707585 0 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 3879513528865 0 1 10 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e52 G with r7_8|b7_8
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 158701058261025 0 1 5 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 146460123930880 2 3 9 8 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 167413654290465 0 1 8 9 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 148658861973760 2 3 9 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
    · exact Or.inr (fast10 3661577493025 0 1 10 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_808 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (r1_8 : G.red 1 8) (r0_11 : G.red 0 11) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · rcases e12 G with r1_4|b1_4
    · rcases e34 G with r3_10|b3_10
      · exact Or.inl (fast9 167263211910705 0 9 1 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_1 G r1_9) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e43 G with r5_7|b5_7
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 167264939933745 0 9 1 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_1 G r1_9) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e18 G with r1_10|b1_10
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 167276097586545 0 9 8 3 2 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e2 G with r0_4|b0_4
                · rcases e15 G with r1_7|b1_7
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 167152698130545 0 4 5 7 6 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 113869333856385 0 4 5 7 6 11 10 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_0 G r0_9))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 620458300545 0 4 5 2 3 6 7 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_9 (r9_0 G r0_9))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 113868176249985 0 4 5 2 3 11 10 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_0 G r0_9))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e3 G with r0_5|b0_5
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 167402628317265 0 4 5 9 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_1 G r1_9) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 167277538312305 0 9 8 5 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 167495137887345 0 4 5 2 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 111777656807680 2 3 6 7 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 148803515134465 0 2 3 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 167496211628145 0 4 5 7 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 148804561050145 0 1 6 7 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 148460974723105 0 1 6 7 3 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 167559562396785 0 4 5 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 151020519235840 2 3 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                  · exact Or.inr (fast10 113284930181665 0 1 7 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 167569307349505 0 2 3 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
            · rcases e32 G with r3_8|b3_8
              · rcases e39 G with r4_9|b4_9
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 653995832865 0 1 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 158480005023105 0 9 8 3 2 5 4 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 3661577493025 0 1 10 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 74182776166945 0 1 10 11 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · rcases e27 G with r2_11|b2_11
          · rcases e24 G with r2_8|b2_8
            · rcases e2 G with r0_4|b0_4
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 111703512713025 0 4 5 1 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 158480004905025 0 9 8 1 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 3659421686305 0 1 10 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 167569307349505 0 2 3 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
            · exact Or.inr (fast10 74330723918080 2 3 10 11 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
          · exact Or.inr (fast10 186333771669760 2 3 7 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
    · rcases e35 G with r3_11|b3_11
      · rcases e53 G with r7_9|b7_9
        · rcases e44 G with r5_8|b5_8
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 158692182884385 0 1 5 8 9 7 6 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_0 G r0_11))
            · exact Or.inr (fast10 76373242911265 0 1 4 11 10 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 436061051425 0 1 4 5 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 76375256177185 0 1 4 11 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148803504282145 0 1 4 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 148804320436480 2 3 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))

theorem b910_809 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (r1_8 : G.red 1 8) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (r6_9 : G.red 6 9) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e55 G with r7_11|b7_11
    · exact Or.inl (fast9 150987263442960 1 8 5 4 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
    · rcases e33 G with r3_9|b3_9
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 150985283757840 1 8 5 4 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e23 G with r2_7|b2_7
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 620491986465 0 1 5 4 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 451819295760 1 6 7 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_1 G r1_8))
              · rcases e46 G with r5_10|b5_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 74287767639585 0 1 10 11 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 93013794619425 0 1 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 384403007265 0 1 5 4 9 3 2 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_7 r7_8 (r8_0 G r0_8))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 633377674785 0 1 8 5 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 150676098541345 0 1 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 129764971551265 0 1 6 7 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e6 G with r0_8|b0_8
            · rcases e22 G with r2_6|b2_6
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 619921573665 0 1 5 4 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 74255807043105 0 1 10 11 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 3888103061025 0 1 10 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 74255773496865 0 1 10 11 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 451030766625 0 1 6 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 3887067059745 0 1 10 5 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 185819668440865 0 1 6 4 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186333941543425 0 2 3 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e45 G with r5_9|b5_9
                · rcases e53 G with r7_9|b7_9
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 74188672991265 0 1 10 11 6 7 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 74186978514465 0 1 10 11 3 2 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 620743648545 0 1 5 4 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 619921569825 0 1 5 4 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 5018789897505 0 1 5 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 5017967818785 0 1 5 10 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 3888929329185 0 1 10 5 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 520571868705 0 1 7 6 3 2 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 185818344159265 0 1 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 520571868705 0 1 7 6 3 2 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 185818379928865 0 1 7 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e57 G with r8_11|b8_11
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 76499816742945 0 1 8 11 10 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 r7_9 (r9_0 G r0_9))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 76497669261345 0 1 8 11 10 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 76497669292065 0 1 8 11 10 5 4 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_0 G r0_9))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 93005489897505 0 1 5 10 11 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e3 G with r0_5|b0_5
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 113889652181025 0 1 4 5 8 11 10 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_0 G r0_9))
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 113889786396705 0 1 4 5 8 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_0 G r0_9))
                                              · rcases e15 G with r1_7|b1_7
                                                · exact Or.inl (fast9 148817200545825 0 1 7 6 9 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                · exact Or.inr (fast10 129764719893025 0 1 7 6 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 148461008269825 0 2 3 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 185853553103905 0 1 4 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 7228435498785 0 1 8 4 5 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 7228435494945 0 1 8 4 5 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 6151272333345 0 1 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 383132923425 0 1 7 6 9 2 3 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_8 (r8_0 G r0_8))
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 113632830554145 0 1 7 6 9 11 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 134730527023360 2 3 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 74049539569185 0 1 10 11 9 2 3 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_5 r5_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 150633972193825 0 1 7 6 3 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 184272149308705 0 1 7 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 619353376545 0 1 7 6 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 619353372705 0 1 7 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57765000118305 0 1 11 10 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 57198344837665 0 1 11 10 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 185852989223425 0 2 3 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 148460712335905 0 1 7 6 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e11 G with r1_3|b1_3
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 383133353505 0 1 7 6 9 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 383385034785 0 1 6 7 9 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 383871562785 0 1 3 2 9 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_0 G r0_8))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 111570373850145 0 1 3 2 10 11 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                                              · rcases e10 G with r1_2|b1_2
                                                · rcases e40 G with r4_10|b4_10
                                                  · exact Or.inl (fast9 94871541449505 0 1 2 9 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                  · rcases e34 G with r3_10|b3_10
                                                    · exact Or.inl (fast9 111570373853985 0 1 2 3 10 11 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                                                    · rcases e50 G with r6_10|b6_10
                                                      · exact Or.inl (fast9 92810007478305 0 1 6 10 11 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                      · rcases e54 G with r7_10|b7_10
                                                        · exact Or.inl (fast9 111571497910305 0 1 6 7 10 11 9 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_8 (r8_0 G r0_8))
                                                        · rcases e19 G with r1_11|b1_11
                                                          · rcases e48 G with r6_8|b6_8
                                                            · exact Or.inl (fast9 307499446800 1 2 3 9 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                                                            · rcases e3 G with r0_5|b0_5
                                                              · rcases e58 G with r9_10|b9_10
                                                                · rcases e32 G with r3_8|b3_8
                                                                  · exact Or.inl (fast9 379090662945 0 1 6 7 9 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                                                  · exact Or.inr (fast10 185836348322305 0 2 3 8 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 186398728794625 0 2 3 4 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 148461008269825 0 2 3 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 59375898368545 0 1 11 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 185819168457505 0 1 2 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 111053228964385 0 1 4 5 10 11 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 97200539050240 2 3 6 7 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                                · exact Or.inr (fast10 185818916795425 0 1 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185818379932705 0 1 7 2 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e14 G with r1_6|b1_6
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 3886952174625 0 1 10 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 74255696351265 0 1 10 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 313591813665 0 1 6 9 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 383382485025 0 1 6 7 9 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 148817452204065 0 1 6 7 9 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 4988440019025 0 4 5 10 1 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_1 G r1_10) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 186333985396225 0 4 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 97483752874240 2 3 7 6 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                          · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e12 G with r1_4|b1_4
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 95176479704865 0 1 4 5 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 95178492936225 0 1 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 74285760145185 0 1 10 11 5 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 74320119359265 0 1 10 11 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 57763017291345 0 5 11 10 1 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_11 (r11_10 G) (r10_1 G r1_10) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 186334555931425 0 1 2 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 148804521767425 0 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 167569558538785 0 1 4 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 130039706886400 2 3 7 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6))
                · exact Or.inr (fast10 186333740204545 0 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e45 G with r5_9|b5_9
              · rcases e47 G with r5_11|b5_11
                · rcases e29 G with r3_5|b3_5
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 74285893838625 0 1 10 11 5 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_0 G r0_9))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 95191377641505 0 1 8 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 620494209825 0 1 2 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 483592127265 0 1 2 3 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 654820000545 0 1 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 150993878004240 1 2 3 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e35 G with r3_11|b3_11
                                          · exact Or.inl (fast9 95039046304545 0 1 2 3 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 95041590669840 1 2 3 5 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                            · exact Or.inr (fast10 113284930181665 0 1 7 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 111069878628865 0 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 132603978330625 0 2 3 7 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 185853234345505 0 1 4 6 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 150677207069185 0 2 3 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 150677485994785 0 1 2 3 7 6 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 150678026924545 0 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 150677208052225 0 2 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (fast10 186333740204545 0 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e21 G with r2_5|b2_5
        · rcases e5 G with r0_7|b0_7
          · rcases e14 G with r1_6|b1_6
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 74285762237985 0 1 10 11 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 208714102305 0 1 9 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 74150871171105 0 1 10 11 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e12 G with r1_4|b1_4
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 509359445025 0 1 5 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 483590034465 0 1 5 2 3 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 345580541985 0 1 5 4 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 620492969505 0 1 4 5 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 483592123425 0 1 3 2 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 298657711905 0 1 4 9 8 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 130038901583905 0 1 3 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 111069878628865 0 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111276855927040 2 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 95137871206945 0 1 6 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 130041560707585 0 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
  · exact Or.inr (fast10 186334019203585 0 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
end WildCycles.Offset
