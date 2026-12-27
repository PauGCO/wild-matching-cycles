import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_41 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (r6_8 : G.red 6 8) (b3_9 : G.blue 3 9) (b2_11 : G.blue 2 11) (r5_6 : G.red 5 6) (r1_7 : G.red 1 7) (r0_4 : G.red 0 4) (b2_9 : G.blue 2 9) (b3_10 : G.blue 3 10) (b1_8 : G.blue 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e43 G with r5_7|b5_7
    · rcases e58 G with r9_10|b9_10
      · exact Or.inl (fast9 167632660856865 0 1 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 158910405476385 0 1 7 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
        · rcases e4 G with r0_6|b0_6
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 167156742684705 0 1 7 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e3 G with r0_5|b0_5
              · rcases e30 G with r3_6|b3_6
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 167125854742305 0 1 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 223431190305 0 1 9 8 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 167125871711265 0 1 5 2 3 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 653761996065 0 1 7 5 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 167126647199265 0 1 7 6 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 113949786326305 0 1 8 3 2 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e8 G with r0_10|b0_10
                        · rcases e51 G with r6_11|b6_11
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 111050795288865 0 1 5 4 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 652922349345 0 1 5 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 167125841162865 0 2 3 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 150664604024865 0 1 5 4 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e31 G with r3_7|b3_7
                                          · exact Or.inl (fast9 158331154229025 0 1 5 4 7 3 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_0 G r0_11))
                                          · rcases e50 G with r6_10|b6_10
                                            · rcases e55 G with r7_11|b7_11
                                              · exact Or.inl (fast9 105554579331105 0 1 5 4 7 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 169541692061200 1 8 9 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                                            · exact Or.inr (fast10 11212168656400 1 8 9 4 5 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_1 G b1_10))
                                        · exact Or.inr (fast10 132240334086400 2 5 4 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                                      · exact Or.inr (fast10 167413537023265 0 1 8 9 2 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 130395294400545 0 1 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e1 G with r0_3|b0_3
                                            · rcases e20 G with r2_4|b2_4
                                              · exact Or.inl (fast9 652955903265 0 1 5 4 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e41 G with r4_11|b4_11
                                                · exact Or.inl (fast9 94558120872225 0 1 5 4 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e49 G with r6_9|b6_9
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 433912580385 0 1 5 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e22 G with r2_6|b2_6
                                                      · rcases e28 G with r3_4|b3_4
                                                        · exact Or.inl (fast9 652955899425 0 1 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                        · rcases e6 G with r0_8|b0_8
                                                          · rcases e19 G with r1_11|b1_11
                                                            · exact Or.inl (fast9 150633166746225 0 2 3 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                            · exact Or.inr (fast10 186034367710480 1 8 9 3 2 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_1 G b1_11))
                                                          · exact Or.inr (fast10 144697454970145 0 1 10 3 2 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 169541519295760 1 8 9 3 2 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_1 G b1_10))
                                                  · exact Or.inr (fast10 169540948756240 1 8 9 6 7 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                                            · exact Or.inr (fast10 167413537023265 0 1 8 9 2 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 11212169889040 1 8 9 3 2 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_1 G b1_10))
                                      · exact Or.inr (fast10 132231843112225 0 1 8 9 2 3 11 10 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 11648795702800 1 6 7 4 5 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                          · exact Or.inr (fast10 59954868855040 2 3 11 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                        · exact Or.inr (fast10 169887438161185 0 1 8 3 2 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 93059065407265 0 1 8 10 11 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_0 G b0_9))
                · rcases e46 G with r5_10|b5_10
                  · rcases e1 G with r0_3|b0_3
                    · rcases e21 G with r2_5|b2_5
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 30975301665 0 1 7 5 4 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 654567285585 0 3 2 5 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_1 G r1_5) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 167827826824225 0 1 8 2 3 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                      · exact Or.inr (fast10 186116085080320 2 5 4 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 113539758990625 0 1 8 9 2 11 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e7 G with r0_9|b0_9
                      · rcases e21 G with r2_5|b2_5
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 654567285585 0 3 2 5 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_1 G r1_5) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 113539758990625 0 1 8 9 2 11 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                        · exact Or.inr (fast10 186116085080320 2 5 4 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 113949786326305 0 1 8 3 2 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 113540295853345 0 1 8 9 2 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 113812349469985 0 1 8 3 2 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 132369180804385 0 1 8 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e40 G with r4_10|b4_10
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 167126898246225 0 2 6 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
        · exact Or.inr (fast10 186260690141440 2 6 7 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e4 G with r0_6|b0_6
        · rcases e14 G with r1_6|b1_6
          · rcases e30 G with r3_6|b3_6
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 167125854742305 0 1 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e5 G with r0_7|b0_7
                · rcases e50 G with r6_10|b6_10
                  · rcases e12 G with r1_4|b1_4
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 167632661839905 0 1 4 5 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 369489053985 0 1 4 5 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 167125891490625 0 3 2 1 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 76529345770000 1 2 3 11 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 9085741541665 0 1 8 9 4 5 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111713176422160 1 4 5 7 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                  · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 113265276896545 0 1 8 3 2 11 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 185969491329280 2 9 8 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 7259338143760 1 6 7 5 4 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 427794318625 0 1 8 3 2 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
  · rcases e46 G with r5_10|b5_10
    · rcases e30 G with r3_6|b3_6
      · rcases e49 G with r6_9|b6_9
        · rcases e21 G with r2_5|b2_5
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 92771414214945 0 1 5 10 11 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 92384867158305 0 1 5 10 11 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
              · rcases e37 G with r4_7|b4_7
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 4767534319905 0 1 5 10 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 26698090785 0 1 7 4 5 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186242671413025 0 1 8 5 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e44 G with r5_8|b5_8
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 370246977825 0 1 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186107382157345 0 1 8 9 3 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186242671413025 0 1 8 5 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186105234556705 0 1 8 9 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186244931798305 0 1 8 3 2 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186107492853025 0 1 8 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 186242675721505 0 1 8 3 2 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_42 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (r6_8 : G.red 6 8) (b3_9 : G.blue 3 9) (b2_11 : G.blue 2 11) (r5_6 : G.red 5 6) (r1_7 : G.red 1 7) (b0_4 : G.blue 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · rcases e18 G with r1_10|b1_10
    · rcases e43 G with r5_7|b5_7
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 580731078945 0 1 7 5 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e4 G with r0_6|b0_6
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 151140523311120 1 7 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
            · rcases e41 G with r4_11|b4_11
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 113249768278305 0 1 5 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 95073550467105 0 1 5 4 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 73667387427105 0 1 10 11 4 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 73669298948385 0 1 10 11 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 150784832897040 1 9 8 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                        · exact Or.inr (fast10 4605657909025 0 1 9 10 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e30 G with r3_6|b3_6
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 73667402172705 0 1 10 11 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 370561550625 0 1 5 7 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 370294163745 0 1 7 5 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 652958118465 0 2 3 1 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 26697107745 0 1 7 5 4 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e22 G with r2_6|b2_6
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 3300268476705 0 1 10 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 15376803105 0 1 8 6 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                        · rcases e51 G with r6_11|b6_11
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 15376799265 0 1 8 6 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 290001914145 0 1 8 9 6 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 76593765713665 0 4 5 11 10 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 183908508770560 2 3 8 9 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11))
                                    · exact Or.inr (fast10 76555228452865 0 4 5 11 10 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 186244937294080 2 3 8 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 150932133406465 0 4 5 9 8 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 148779287852065 0 1 3 2 9 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e23 G with r2_7|b2_7
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 3300301047585 0 1 10 5 4 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 132231574742305 0 1 8 9 2 3 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_0 G b0_4))
                        · exact Or.inr (fast10 148448575374625 0 1 8 3 2 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 132366607205665 0 1 8 3 2 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · rcases e17 G with r1_9|b1_9
                  · rcases e21 G with r2_5|b2_5
                    · rcases e44 G with r5_8|b5_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 22354037025 0 1 7 6 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 10046002267920 1 9 8 6 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_1 G r1_10))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 3594997139745 0 1 10 9 8 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 57207226171425 0 1 11 10 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 57177161532705 0 1 11 10 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 369526059585 0 2 3 1 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 224789989665 0 1 9 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 167497014326305 0 1 3 2 9 8 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 148794857109025 0 1 3 8 9 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e56 G with r8_10|b8_10
                                    · exact Or.inl (fast9 129764727720225 0 1 7 6 8 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 111276848219905 0 4 9 8 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 76281457837825 0 4 5 11 10 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 57794523461665 0 1 11 10 7 6 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_0 G b0_4))
                      · exact Or.inr (fast10 111777656807680 2 3 6 7 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 186116085080320 2 5 4 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 167333906240545 0 1 9 2 3 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
          · exact Or.inr (fast10 132167317476865 0 4 9 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · rcases e7 G with r0_9|b0_9
        · rcases e16 G with r1_8|b1_8
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 652957987425 0 2 3 4 5 1 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_6 r6_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e50 G with r6_10|b6_10
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 654567289425 0 2 3 5 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_1 G r1_5) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e19 G with r1_11|b1_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 5052609606225 0 2 3 10 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_1 G r1_10) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167276214353985 0 9 8 1 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 652958118465 0 2 3 1 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 186180397576225 0 1 3 8 9 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 652908769905 0 2 3 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 57828883197985 0 1 11 10 7 6 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                    · exact Or.inr (fast10 53221097362465 0 1 11 2 3 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 113264740156705 0 1 8 3 2 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 111777600931585 0 4 5 7 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e45 G with r5_9|b5_9
      · rcases e52 G with r7_8|b7_8
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 361723529505 0 1 7 8 9 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
          · exact Or.inr (fast10 3952528225825 0 1 10 7 6 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 516275112225 0 1 7 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · exact Or.inr (fast10 74174095328545 0 1 10 11 2 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 74247109764385 0 1 10 11 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 111670274459425 0 1 6 7 10 11 2 3 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_0 G b0_4))

theorem b910_43 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (r6_8 : G.red 6 8) (b3_9 : G.blue 3 9) (b2_11 : G.blue 2 11) (r5_6 : G.red 5 6) (b1_7 : G.blue 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · rcases e7 G with r0_9|b0_9
    · rcases e12 G with r1_4|b1_4
      · rcases e31 G with r3_7|b3_7
        · rcases e2 G with r0_4|b0_4
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 653993063025 0 2 3 7 6 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 654566249505 0 1 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 74329248781840 1 7 10 11 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 93012617754145 0 1 7 10 11 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · rcases e46 G with r5_10|b5_10
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 93013542961185 0 1 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 5051004629505 0 2 3 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e43 G with r5_7|b5_7
                · rcases e6 G with r0_8|b0_8
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 130330855145505 0 1 4 6 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 652959101505 0 2 3 1 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 76519261274145 0 1 4 11 10 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 111080877787425 0 1 4 5 10 11 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 652956882465 0 1 4 5 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 654568587825 0 2 1 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 151078163526160 1 2 3 5 4 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e16 G with r1_8|b1_8
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 167559633764385 0 1 4 6 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 132231747477760 2 3 8 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                              · exact Or.inr (fast10 130405206860560 1 3 2 6 7 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 176502554060065 0 1 7 6 2 3 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_0 G b0_11))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 652958979105 0 1 4 2 3 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 93021207553825 0 1 7 10 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 93021214892065 0 1 7 10 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e9 G with r0_11|b0_11
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 167276165005425 0 9 8 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 169694698174480 1 7 5 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 176365051939105 0 1 7 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
          · rcases e51 G with r6_11|b6_11
            · rcases e16 G with r1_8|b1_8
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 113249785973025 0 1 4 5 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e22 G with r2_6|b2_6
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 652959101505 0 2 3 1 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 654814954785 0 1 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150656298188865 0 5 4 1 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 653964739185 0 2 6 7 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 169737917397025 0 1 7 5 4 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 76457403949840 1 3 2 11 10 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
                  · exact Or.inr (fast10 186252104515840 2 6 7 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
              · exact Or.inr (fast10 95219969700880 1 7 3 2 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 183908509753600 2 3 8 9 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11))
      · rcases e50 G with r6_10|b6_10
        · rcases e44 G with r5_8|b5_8
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 5050973172225 0 2 3 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e5 G with r0_7|b0_7
              · rcases e45 G with r5_9|b5_9
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57827531292705 0 1 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 652955899425 0 1 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130395294400545 0 1 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 298872506145 0 1 5 9 8 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 652926661665 0 1 3 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 76519257933345 0 1 5 11 10 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 111703583896065 0 2 3 6 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 94784173803280 1 4 9 8 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (fast10 132313346486305 0 1 3 4 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 652922349345 0 1 5 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 150996562354960 1 3 2 8 9 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
                                  · rcases e56 G with r8_10|b8_10
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167568204890625 0 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 186116082982945 0 1 4 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 76375947116560 1 4 5 11 10 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_1 G b1_7))
                                · exact Or.inr (fast10 132313346486305 0 1 3 4 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 186043068470800 1 4 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 150932133406480 1 4 5 9 8 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
              · exact Or.inr (fast10 150932130326305 0 1 4 9 8 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
          · exact Or.inr (fast10 150996557915920 1 4 5 8 9 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
        · exact Or.inr (fast10 132167569135120 1 4 9 8 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
    · rcases e29 G with r3_5|b3_5
      · rcases e50 G with r6_10|b6_10
        · rcases e47 G with r5_11|b5_11
          · rcases e2 G with r0_4|b0_4
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 442519602465 0 1 5 3 2 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e14 G with r1_6|b1_6
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 76308821901345 0 1 5 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 113249753532705 0 1 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 223429953825 0 1 9 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 105913951226145 0 1 6 8 9 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 75866406749985 0 1 5 11 10 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 590393394465 0 1 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 111050749085985 0 1 4 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e45 G with r5_9|b5_9
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 148472828282145 0 1 5 3 2 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 111639159386625 0 2 3 6 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 149161613934625 0 1 4 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 93046986798625 0 1 7 10 11 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 93021207557665 0 1 7 10 11 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 113976419583265 0 1 7 6 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 111050732374305 0 1 6 4 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 130430376712225 0 1 7 5 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 111777647986465 0 1 6 7 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 93012617754145 0 1 7 10 11 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
          · rcases e37 G with r4_7|b4_7
            · rcases e20 G with r2_4|b2_4
              · rcases e30 G with r3_6|b3_6
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 223432173345 0 1 9 8 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57174698518305 0 1 11 10 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167125888419105 0 1 5 3 2 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3299954034465 0 1 10 6 7 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 40671528225 0 1 5 3 2 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 131942841583905 0 1 5 4 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 109578658285345 0 1 10 7 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 113498811308065 0 1 9 4 5 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 176403779183905 0 1 7 6 2 3 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 123833378493985 0 1 7 6 3 2 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 93046983596065 0 1 7 10 11 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 106279776585505 0 1 7 4 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 111777396328225 0 1 7 6 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 93046985815585 0 1 7 10 11 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_0 G b0_9))
  · exact Or.inr (fast10 92909548959265 0 1 7 10 11 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))

theorem b910_44 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (b6_8 : G.blue 6 8) (r2_5 : G.red 2 5) (r2_9 : G.red 2 9) (r0_4 : G.red 0 4) (b7_8 : G.blue 7 8) (r5_11 : G.red 5 11) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e50 G with r6_10|b6_10
    · exact Or.inl (fast9 75868285208865 0 1 5 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 73668630243105 0 1 10 11 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
      · rcases e3 G with r0_5|b0_5
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 73668983027745 0 1 10 11 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 70370761205025 0 1 5 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 3300552959265 0 1 10 5 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · exact Or.inr (fast10 183908761411840 2 3 8 9 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
        · rcases e14 G with r1_6|b1_6
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 52778576209185 0 1 11 5 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · exact Or.inr (fast10 57756130803745 0 1 11 10 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 88541885980705 0 1 6 7 11 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 74101079738145 0 1 10 11 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
    · rcases e23 G with r2_7|b2_7
      · exact Or.inl (fast9 73669298161185 0 1 10 11 5 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
      · rcases e4 G with r0_6|b0_6
        · rcases e56 G with r8_10|b8_10
          · exact Or.inl (fast9 3659470997025 0 1 10 8 9 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 111050833277505 0 2 3 1 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e3 G with r0_5|b0_5
              · rcases e43 G with r5_7|b5_7
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 3300555048225 0 1 10 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 287921693985 0 1 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 74010885453345 0 1 10 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 73667435849505 0 1 10 11 5 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 74217191139105 0 1 10 11 5 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e7 G with r0_9|b0_9
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 74287102851105 0 1 10 11 7 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 619891095585 0 1 4 6 7 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 111714112783120 1 4 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                                      · exact Or.inr (fast10 167844469814305 0 1 3 2 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 186232047219745 0 1 3 2 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 113628537299200 2 3 7 6 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
                                · exact Or.inr (fast10 7260513510160 1 3 2 4 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 167170702320400 1 3 2 4 5 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_1 G b1_8))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 73669299209505 0 1 10 11 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · exact Or.inr (fast10 186189100622080 2 3 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e6 G with r0_8|b0_8
                  · rcases e22 G with r2_6|b2_6
                    · rcases e9 G with r0_11|b0_11
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 76454816646945 0 1 5 11 10 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 57684188995840 2 3 11 10 6 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_2 G b2_7))
                      · exact Or.inr (fast10 176511619904545 0 1 3 2 7 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 57764531872000 2 3 11 10 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6))
                  · exact Or.inr (fast10 76529345769505 0 1 3 11 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 581274514465 0 1 3 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · rcases e11 G with r1_3|b1_3
          · rcases e8 G with r0_10|b0_10
            · rcases e19 G with r1_11|b1_11
              · rcases e46 G with r5_10|b5_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 3850274933025 0 1 10 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 10264980698145 0 1 3 2 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 10239311557665 0 1 3 2 9 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 9897056350785 0 2 3 1 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 113903505789985 0 1 7 2 3 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                · exact Or.inr (fast10 57692841713920 2 3 11 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 130085978453025 0 1 3 2 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 57546555553825 0 1 11 10 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e43 G with r5_7|b5_7
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 73669012883745 0 1 10 11 5 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                · exact Or.inr (fast10 169841026024705 0 6 7 3 2 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169768015724545 0 6 7 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e3 G with r0_5|b0_5
            · rcases e43 G with r5_7|b5_7
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 73669267491105 0 1 10 11 4 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_0 G r0_2))
                · exact Or.inr (fast10 132304756682785 0 1 3 8 9 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 589927232545 0 1 3 2 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
            · exact Or.inr (fast10 581274514465 0 1 3 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))

theorem b910_45 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (b6_8 : G.blue 6 8) (r2_5 : G.red 2 5) (r2_9 : G.red 2 9) (r0_4 : G.red 0 4) (b7_8 : G.blue 7 8) (r5_11 : G.red 5 11) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e56 G with r8_10|b8_10
    · exact Or.inl (fast9 111274171564545 0 2 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
    · rcases e23 G with r2_7|b2_7
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 75868603967265 0 1 5 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 70804837500705 0 1 5 11 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 76280920803105 0 1 5 11 10 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e29 G with r3_5|b3_5
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 287921693985 0 1 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e1 G with r0_3|b0_3
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 75868285212705 0 1 5 11 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 442536314145 0 1 5 3 2 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 167127213868065 0 1 5 2 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 167127465330465 0 1 5 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 158331126101025 0 1 3 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 590108428065 0 1 5 4 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 167126932792065 0 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e55 G with r7_11|b7_11
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 158331877746465 0 1 6 4 5 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 4916031922960 1 3 2 10 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                                            · exact Or.inr (fast10 64279648149760 2 3 11 7 6 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_2 G b2_10))
                                          · exact Or.inr (fast10 6015789970465 0 1 3 2 10 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 5543065695265 0 1 3 2 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 5542814037025 0 1 3 2 10 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 75868319319585 0 1 5 11 10 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 207610156065 0 1 9 2 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                · exact Or.inr (fast10 183843474675745 0 1 9 8 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e20 G with r2_4|b2_4
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 92360708458785 0 1 5 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 92360993736225 0 1 5 10 11 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 184053105985825 0 1 7 6 8 9 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186252138053665 0 1 7 6 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 185839812773665 0 1 7 6 8 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185848407949345 0 1 7 6 5 4 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e51 G with r6_11|b6_11
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 87961809549345 0 1 7 6 11 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · exact Or.inr (fast10 6611375061025 0 1 8 6 7 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 113813507080225 0 1 8 7 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 113821811802145 0 1 7 6 8 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e27 G with r2_11|b2_11
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 113249852343585 0 1 5 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 113249835631905 0 1 5 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e12 G with r1_4|b1_4
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150634509829665 0 1 4 6 7 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 111052977276705 0 1 4 5 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 87963233121825 0 1 4 5 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 7986901000225 0 1 8 9 4 5 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                              · exact Or.inr (fast10 167424100114465 0 1 4 9 8 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                            · exact Or.inr (fast10 167140068401185 0 1 8 6 7 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 344478807585 0 1 7 6 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 148860429183265 0 1 8 7 6 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 75868570781985 0 1 5 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · exact Or.inr (fast10 167560432033825 0 1 7 6 8 9 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (fast10 10411878817825 0 1 7 6 5 4 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_0 G b0_3))
              · rcases e15 G with r1_7|b1_7
                · rcases e27 G with r2_11|b2_11
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 123146181384225 0 1 7 6 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 3806508654625 0 1 10 7 6 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                  · exact Or.inr (fast10 186189100622080 2 3 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 169686162898960 1 7 6 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_1 G b1_10))
      · rcases e5 G with r0_7|b0_7
        · rcases e1 G with r0_3|b0_3
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 290319697185 0 1 8 9 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e43 G with r5_7|b5_7
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 92567692050945 0 2 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 88186825409025 0 2 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 113249753532705 0 1 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 371920929825 0 1 5 2 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 506862016545 0 1 6 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 57555404857600 2 3 11 10 9 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                          · exact Or.inr (fast10 3334633768225 0 1 10 3 2 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e28 G with r3_4|b3_4
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 619636488225 0 1 5 7 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 151351476643105 0 1 6 7 2 3 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 169841026028560 1 6 7 2 3 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 580955759905 0 1 6 7 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 169541155194640 1 8 9 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
          · rcases e59 G with r9_11|b9_11
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 76075017634305 0 2 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 3743068563745 0 1 10 5 4 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 74038911215905 0 1 10 11 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
        · rcases e29 G with r3_5|b3_5
          · rcases e41 G with r4_11|b4_11
            · rcases e46 G with r5_10|b5_10
              · rcases e12 G with r1_4|b1_4
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 70371048125985 0 1 4 11 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 483339228705 0 1 4 5 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 75866459830305 0 1 4 11 10 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                      · exact Or.inr (fast10 74322915907105 0 1 10 11 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                · exact Or.inr (fast10 130041409407265 0 1 4 9 8 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 3743605426465 0 1 10 5 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 74112345409825 0 1 10 11 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
          · exact Or.inr (fast10 3662004259105 0 1 10 8 9 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_0 G b0_7))
  · rcases e28 G with r3_4|b3_4
    · rcases e43 G with r5_7|b5_7
      · rcases e12 G with r1_4|b1_4
        · rcases e56 G with r8_10|b8_10
          · exact Or.inl (fast9 95137824966945 0 1 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e29 G with r3_5|b3_5
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 289782957345 0 1 8 9 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 105554533124385 0 1 4 6 7 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 111630499383585 0 1 4 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 132353721845025 0 1 4 3 2 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 131942811109665 0 1 4 6 7 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · exact Or.inr (fast10 97047369770785 0 1 8 9 11 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 74248553562145 0 1 10 11 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 148724422869025 0 1 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 74255864123425 0 1 10 11 3 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
        · exact Or.inr (fast10 132240331989025 0 1 4 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · rcases e19 G with r1_11|b1_11
        · rcases e56 G with r8_10|b8_10
          · exact Or.inl (fast9 57608396965665 0 1 11 10 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_0 G r0_4))
          · rcases e23 G with r2_7|b2_7
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 52778542405665 0 1 11 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 57610988888065 0 3 11 10 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e59 G with r9_11|b9_11
              · rcases e11 G with r1_3|b1_3
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 53328298182945 0 1 11 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 74257736422945 0 1 10 11 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                · exact Or.inr (fast10 589927232545 0 1 3 2 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 109215012124705 0 1 10 8 9 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 53212942385185 0 1 11 3 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 74185259241505 0 1 10 11 3 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))

theorem b910_46 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (b6_8 : G.blue 6 8) (r2_5 : G.red 2 5) (r2_9 : G.red 2 9) (r0_4 : G.red 0 4) (b7_8 : G.blue 7 8) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e4 G with r0_6|b0_6
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 111052691407905 0 1 5 2 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
      · rcases e1 G with r0_3|b0_3
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 92359135601505 0 3 2 10 11 1 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) r4_6 (r6_0 G r0_6))
          · rcases e5 G with r0_7|b0_7
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 290319697185 0 1 8 9 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e8 G with r0_10|b0_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 9896197388385 0 7 6 4 5 1 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_10 (r10_0 G r0_10))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e42 G with r5_6|b5_6
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 371920929825 0 1 5 2 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 150634539451425 0 1 5 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 151076598842625 0 4 6 7 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 360915236385 0 1 5 8 9 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e56 G with r8_10|b8_10
                                    · exact Or.inl (fast9 10411071002145 0 1 5 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 151114199619105 0 1 5 6 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 113249784993825 0 1 5 4 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e3 G with r0_5|b0_5
                                            · rcases e9 G with r0_11|b0_11
                                              · exact Or.inl (fast9 167125854742305 0 1 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e20 G with r2_4|b2_4
                                                · rcases e29 G with r3_5|b3_5
                                                  · rcases e24 G with r2_8|b2_8
                                                    · exact Or.inl (fast9 654532691745 0 1 5 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                    · rcases e37 G with r4_7|b4_7
                                                      · exact Or.inl (fast9 619921569825 0 1 5 4 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                                                      · exact Or.inr (fast10 175945640522785 0 1 3 2 8 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 185845504356385 0 1 3 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 175954481984545 0 1 3 2 4 5 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 148452955205665 0 1 3 8 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 176430085841680 1 3 2 6 7 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_1 G b1_11))
                                  · exact Or.inr (fast10 130443870011425 0 1 8 6 7 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 111713231314960 1 3 6 7 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 186107499454480 1 3 8 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 176429834183440 1 3 2 7 6 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_1 G b1_11))
                · exact Or.inr (fast10 64216610701345 0 1 11 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
            · rcases e46 G with r5_10|b5_10
              · rcases e11 G with r1_3|b1_3
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 482734282785 0 1 5 4 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 129742512141345 0 1 3 2 5 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 3300519155745 0 1 10 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 53221628676385 0 1 11 5 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 74185516122145 0 1 10 11 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 150996562358305 0 1 3 8 9 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
              · exact Or.inr (fast10 57692841705505 0 1 11 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
        · rcases e15 G with r1_7|b1_7
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 111052976161905 0 4 5 2 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e29 G with r3_5|b3_5
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 287921693985 0 1 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e30 G with r3_6|b3_6
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 442536314145 0 1 5 3 2 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 619354355745 0 1 7 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 130443870011425 0 1 8 6 7 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 123435370258465 0 1 8 9 4 5 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
              · exact Or.inr (fast10 53284531904545 0 1 11 7 6 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
          · exact Or.inr (fast10 158764347400225 0 1 7 6 8 9 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
    · rcases e16 G with r1_8|b1_8
      · rcases e11 G with r1_3|b1_3
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 289214499105 0 1 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e18 G with r1_10|b1_10
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 111052688274465 0 1 3 2 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 130030269695265 0 1 8 9 2 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e10 G with r1_2|b1_2
                  · rcases e1 G with r0_3|b0_3
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 289776690465 0 1 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 7992943125345 0 3 2 9 8 1 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 298366608225 0 3 2 9 8 1 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 167487525486625 0 1 7 8 9 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                    · exact Or.inr (fast10 132231748460545 0 3 8 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 158763642733345 0 1 2 3 8 9 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_0 G b0_6))
            · exact Or.inr (fast10 74185264463905 0 1 10 11 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 70886729592865 0 1 3 11 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 132231748452385 0 1 8 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 64216610709760 2 3 11 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10))

theorem b910_47 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (b6_8 : G.blue 6 8) (r2_5 : G.red 2 5) (r2_9 : G.red 2 9) (b0_4 : G.blue 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e11 G with r1_3|b1_3
    · rcases e19 G with r1_11|b1_11
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e46 G with r5_10|b5_10
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 57754430867745 0 1 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e14 G with r1_6|b1_6
              · rcases e56 G with r8_10|b8_10
                · exact Or.inl (fast9 7176946190625 0 1 6 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 158845663184400 1 7 6 4 5 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 580699621665 0 1 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 94558158860865 0 2 3 1 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 57176875206945 0 1 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · exact Or.inr (fast10 111070441273345 0 4 5 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 9897056350785 0 2 3 1 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 169549571983105 0 4 9 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 111704634191905 0 1 6 7 10 11 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
          · rcases e23 G with r2_7|b2_7
            · rcases e4 G with r0_6|b0_6
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 369526060065 0 1 3 2 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 436093585185 0 1 5 4 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 57176909743905 0 1 11 10 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e17 G with r1_9|b1_9
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 590108428065 0 1 5 4 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 52778542405665 0 1 11 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e56 G with r8_10|b8_10
                                    · exact Or.inl (fast9 57610694821665 0 1 11 10 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 53137494246945 0 1 11 8 9 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 92359135601505 0 3 2 10 11 1 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                          · exact Or.inr (fast10 64216610709760 2 3 11 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10))
                                      · exact Or.inr (fast10 92404479846145 0 4 5 10 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 148456678776865 0 1 6 7 8 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158331658642305 0 3 2 5 4 6 7 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 186051663757345 0 1 9 4 5 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e18 G with r1_10|b1_10
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 74103369238305 0 1 10 11 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 73668780099105 0 1 10 11 7 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 74079754781985 0 1 10 11 2 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                      · exact Or.inr (fast10 75902400209665 0 3 2 11 10 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 74248552587265 0 3 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 550921189665 0 1 3 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 57755878170625 0 3 11 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 3743471214625 0 1 10 5 4 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                · exact Or.inr (fast10 3334884443425 0 1 10 3 2 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 131964004360225 0 1 6 7 8 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 8819557679905 0 1 2 3 8 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · rcases e24 G with r2_8|b2_8
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 516275112225 0 1 7 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast10 132240335069185 0 4 5 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 92395923465985 0 4 5 10 11 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 57692841713920 2 3 11 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
      · rcases e45 G with r5_9|b5_9
        · rcases e23 G with r2_7|b2_7
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 298621208865 0 1 5 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e3 G with r0_5|b0_5
              · rcases e22 G with r2_6|b2_6
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 581524534305 0 1 3 2 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 588502152225 0 1 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 113546187770145 0 1 5 9 8 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e56 G with r8_10|b8_10
                          · exact Or.inl (fast9 7176983688225 0 1 3 2 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 130292221228065 0 1 3 2 6 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167125890511905 0 1 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 131941489062945 0 1 3 2 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 94558127404065 0 1 3 2 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 550921189665 0 1 3 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 53431121892385 0 1 11 2 3 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                              · exact Or.inr (fast10 61870993702945 0 1 11 9 8 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e29 G with r3_5|b3_5
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 95137830024225 0 1 3 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 289500824865 0 1 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 148434948786465 0 1 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 550921189665 0 1 3 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 131955699638305 0 1 8 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 57206374039585 0 1 11 10 6 7 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 276615935265 0 1 3 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 580699621665 0 1 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186051663765760 2 3 9 4 5 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 57214702880545 0 1 11 10 7 6 2 3 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_0 G b0_4))
              · exact Or.inr (fast10 57755879145505 0 1 11 10 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 53431121888545 0 1 11 3 2 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · exact Or.inr (fast10 57755878162465 0 1 11 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 76520866066465 0 1 3 11 10 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
  · rcases e50 G with r6_10|b6_10
    · rcases e11 G with r1_3|b1_3
      · rcases e27 G with r2_11|b2_11
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 94558127404065 0 1 3 2 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 92939613724705 0 1 7 10 11 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 93012617754145 0 1 7 10 11 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
      · exact Or.inr (fast10 76520866066465 0 1 3 11 10 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
    · exact Or.inr (fast10 111704382533665 0 1 7 6 10 11 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))

theorem b910_48 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (b6_8 : G.blue 6 8) (r2_5 : G.red 2 5) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e15 G with r1_7|b1_7
    · rcases e44 G with r5_8|b5_8
      · rcases e4 G with r0_6|b0_6
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 92361281516145 0 2 3 10 11 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 298657526385 0 2 3 9 8 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 167126646458145 0 1 7 6 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e19 G with r1_11|b1_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 57544130691105 0 1 11 10 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 52778542401825 0 1 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 158692183375905 0 1 5 8 9 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 167127465329265 0 2 5 4 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 105553996384545 0 1 7 6 4 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 106206831378465 0 1 7 6 4 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e55 G with r7_11|b7_11
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 140739471823905 0 1 5 2 3 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                      · rcases e23 G with r2_7|b2_7
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 52796008565025 0 1 11 8 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 74377928411425 0 1 10 11 8 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 74395141821985 0 1 10 11 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 109579513910305 0 1 10 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 3953098642465 0 1 10 2 3 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 158331658646145 0 2 3 5 4 6 7 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 95285866144000 2 3 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e1 G with r0_3|b0_3
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 111051554199585 0 1 7 6 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 158331126100545 0 2 3 1 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 653715113505 0 1 7 6 4 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 186189097476880 1 3 2 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 57755868113185 0 1 11 10 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 60101490656545 0 1 11 3 2 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e17 G with r1_9|b1_9
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 369526059585 0 2 3 1 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · exact Or.inr (fast10 186189097219105 0 1 3 2 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186051658273825 0 1 9 2 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e16 G with r1_8|b1_8
          · rcases e18 G with r1_10|b1_10
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 74174090479905 0 1 10 11 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e10 G with r1_2|b1_2
                · rcases e3 G with r0_5|b0_5
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 289214499105 0 1 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 14869170465 0 1 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 73667402172705 0 1 10 11 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 57176342659665 0 2 11 10 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 129743253211425 0 1 7 6 4 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_0 G r0_2))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e29 G with r3_5|b3_5
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 40638952065 0 2 3 5 4 6 7 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 113911962027265 0 6 7 3 2 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 186189100622080 2 3 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 132218857153825 0 1 4 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 132218859250945 0 5 4 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 132240331793185 0 1 2 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · rcases e20 G with r2_4|b2_4
              · rcases e29 G with r3_5|b3_5
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 362508978465 0 1 5 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 111338444589345 0 1 8 9 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 370246977825 0 1 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 111051554195745 0 1 7 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150634790913825 0 1 5 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 141245172156705 0 1 7 6 5 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e56 G with r8_10|b8_10
                                    · exact Or.inl (fast9 148460717213985 0 1 7 6 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 15439713825 0 1 8 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 74185510508065 0 1 10 11 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 74148493153825 0 1 10 11 3 2 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 74249683363105 0 1 10 11 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 74257736422945 0 1 10 11 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                · exact Or.inr (fast10 74255864123425 0 1 10 11 3 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 74255857833505 0 1 10 11 3 2 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
          · exact Or.inr (fast10 132231741859105 0 1 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 57893316010240 2 3 11 10 7 6 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9))
    · rcases e3 G with r0_5|b0_5
      · rcases e8 G with r0_10|b0_10
        · rcases e12 G with r1_4|b1_4
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e44 G with r5_8|b5_8
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 443799505185 0 1 4 6 7 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e4 G with r0_6|b0_6
                  · rcases e33 G with r3_9|b3_9
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 150660279631905 0 1 4 6 7 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 150634509829665 0 1 4 6 7 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 506878724385 0 1 4 6 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 88467740789025 0 1 4 5 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 76568119025920 2 3 8 11 10 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_2 G b2_9))
                            · exact Or.inr (fast10 57902725669120 2 3 11 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 113251107178785 0 1 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 113251115534625 0 1 4 6 7 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 150635077239585 0 1 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 4916283585040 1 2 3 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 150634509829665 0 1 4 6 7 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 150660279631905 0 1 4 6 7 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 150633167672865 0 1 4 6 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 92801366952225 0 1 4 10 11 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 369441868065 0 1 4 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 3300237019425 0 1 10 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 73667435849505 0 1 10 11 5 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                            · exact Or.inr (fast10 113612682830080 2 3 6 8 9 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 150634508781345 0 1 4 6 7 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e42 G with r5_6|b5_6
                                            · rcases e1 G with r0_3|b0_3
                                              · rcases e51 G with r6_11|b6_11
                                                · exact Or.inl (fast9 94558074673185 0 1 4 6 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 111050833273665 0 3 2 1 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 148797682758160 1 2 3 8 9 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                                              · exact Or.inr (fast10 167560432033825 0 1 7 6 8 9 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 186262049071360 2 3 6 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_2 G b2_11))
                                          · exact Or.inr (fast10 132629463127585 0 1 7 6 3 2 11 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_0 G b0_9))
                                      · exact Or.inr (fast10 57902474010880 2 3 11 10 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 95146532339745 0 1 4 5 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 132375342415905 0 1 4 5 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                            · rcases e1 G with r0_3|b0_3
                                              · exact Or.inl (fast9 111050749089825 0 1 4 6 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                              · rcases e19 G with r1_11|b1_11
                                                · rcases e58 G with r9_10|b9_10
                                                  · exact Or.inl (fast9 113838112572705 0 1 4 5 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e24 G with r2_8|b2_8
                                                    · exact Or.inl (fast9 131963025557025 0 1 4 5 8 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 130131221029120 2 3 5 4 9 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_2 G b2_8))
                                                · exact Or.inr (fast10 53284531904545 0 1 11 7 6 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 93021214892065 0 1 7 10 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 167497939820800 2 3 5 4 9 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                                    · exact Or.inr (fast10 186189100622080 2 3 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                                · exact Or.inr (fast10 167489287102720 2 3 6 8 9 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e43 G with r5_7|b5_7
                            · rcases e20 G with r2_4|b2_4
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 9897020458785 0 1 4 6 7 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 654537138945 0 3 2 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 74248542529825 0 1 10 11 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 169686155560720 1 7 6 8 9 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 150783421384545 0 9 8 5 4 1 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_2 r2_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 169687723160080 1 2 3 8 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 169694698174480 1 7 5 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 74385981475105 0 1 10 11 7 6 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 92948360357665 0 1 7 10 11 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 57893316010240 2 3 11 10 7 6 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9))
          · rcases e4 G with r0_6|b0_6
            · rcases e40 G with r4_10|b4_10
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 9897336394785 0 1 5 2 3 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                · rcases e44 G with r5_8|b5_8
                  · rcases e9 G with r0_11|b0_11
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 10258113626145 0 1 5 8 9 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 167422126928385 0 2 3 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 167127213868065 0 1 5 2 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 73668730751265 0 1 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 167144393736225 0 1 5 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 6150400910145 0 3 2 1 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 76520866066960 1 2 3 11 10 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_1 G b1_4))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 3300237023265 0 1 10 4 6 7 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 718706805025 0 1 4 5 7 6 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 169549823641360 1 4 9 8 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 167424100114465 0 1 4 9 8 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 75866457007905 0 1 5 11 10 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 185845500040225 0 1 4 2 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186115797778465 0 1 4 9 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 150996557919760 1 4 5 8 9 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
              · exact Or.inr (fast10 74185510639120 1 4 10 11 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 132218857153825 0 1 4 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 169759454824225 0 1 7 6 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 572114167585 0 1 7 6 8 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 130443870019840 2 3 8 6 7 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9))

theorem b910_49 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r1_8 : G.red 1 8) (b4_9 : G.blue 4 9) (b5_8 : G.blue 5 8) (b5_9 : G.blue 5 9) (r6_10 : G.red 6 10) (b8_11 : G.blue 8 11) (b9_10 : G.blue 9 10) (r0_3 : G.red 0 3) (b9_11 : G.blue 9 11) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 57176875206945 0 1 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 57176584722465 0 1 11 10 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
      · rcases e5 G with r0_7|b0_7
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 113475586097745 0 2 9 8 1 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 57174696298785 0 1 11 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 129782184424065 0 2 3 7 6 10 11 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_0 G r0_8))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 57177104873505 0 1 11 10 6 4 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_0 G r0_7))
                · exact Or.inr (fast10 167649756861985 0 1 5 4 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
        · rcases e48 G with r6_8|b6_8
          · rcases e49 G with r6_9|b6_9
            · rcases e51 G with r6_11|b6_11
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 14837717025 0 1 8 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 113537544394785 0 1 8 9 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e11 G with r1_3|b1_3
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 53212296026145 0 1 11 6 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 105555386710305 0 1 3 4 5 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 57617070197025 0 1 11 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 6153080960545 0 1 5 4 10 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                          · exact Or.inr (fast10 149055232824865 0 1 5 4 3 2 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_0 G b0_7))
                      · exact Or.inr (fast10 111633188795425 0 1 3 2 10 11 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 6943505942305 0 1 5 4 9 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 146680266883105 0 1 5 4 10 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 111633333747745 0 1 5 4 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 130123167957025 0 1 5 4 9 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
  · rcases e20 G with r2_4|b2_4
    · rcases e5 G with r0_7|b0_7
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 94560269341185 0 2 4 5 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 290263041825 0 1 8 9 6 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 290313426465 0 1 8 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e26 G with r2_10|b2_10
              · rcases e2 G with r0_4|b0_4
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 4412945294625 0 1 8 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 289206147105 0 1 8 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 167127499887105 0 2 4 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 7698033230625 0 1 2 3 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 167127227450145 0 1 2 3 7 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 167126925457185 0 1 3 7 6 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 186334307426320 1 3 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 167126964253185 0 2 3 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 186334308217360 1 2 3 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e15 G with r1_7|b1_7
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 113250637796385 0 1 7 2 3 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 15155500065 0 1 8 2 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 75868601021985 0 1 4 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 5499861038625 0 1 4 5 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 8797590611745 0 1 4 5 7 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 654244538145 0 1 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e55 G with r7_11|b7_11
                                                · exact Or.inl (fast9 131943157158945 0 1 4 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                · rcases e30 G with r3_6|b3_6
                                                  · rcases e38 G with r4_8|b4_8
                                                    · rcases e29 G with r3_5|b3_5
                                                      · exact Or.inl (fast9 7699135944225 0 1 4 5 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 5528495757345 0 1 7 6 10 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) r4_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                                        · exact Or.inr (fast10 181928778268705 0 1 5 4 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 130453343567905 0 1 5 4 8 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 176512253842465 0 1 5 2 3 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 176511400310305 0 1 6 7 5 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186334558815265 0 1 5 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186332865586465 0 1 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 106135523709985 0 1 5 2 3 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 186196302364705 0 1 7 6 9 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186195425650465 0 1 5 4 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e52 G with r7_8|b7_8
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 8810143287585 0 1 8 7 6 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 129756414646305 0 1 8 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 5500083581985 0 1 3 2 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 53191150031905 0 1 11 2 3 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 97263839491105 0 1 3 2 11 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 57554551570465 0 1 11 10 9 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · rcases e43 G with r5_7|b5_7
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167126964253185 0 2 3 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e30 G with r3_6|b3_6
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 40070754945 0 2 3 6 7 5 4 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4) r1_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 167512317912865 0 1 5 4 9 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                      · exact Or.inr (fast10 186161166579745 0 1 5 4 9 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e38 G with r4_8|b4_8
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167140380640545 0 1 8 4 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_2 G r2_4) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 186230942758945 0 1 5 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 169566724890880 2 3 9 6 7 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_2 G b2_10))
      · rcases e48 G with r6_8|b6_8
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 14303073825 0 1 8 6 7 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
          · rcases e22 G with r2_6|b2_6
            · rcases e26 G with r2_10|b2_10
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 131954353965345 0 1 8 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e49 G with r6_9|b6_9
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 113263991887905 0 1 8 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 6599340233505 0 1 2 4 5 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 94560265212705 0 1 2 4 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 290028164385 0 1 8 9 2 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 113537544394785 0 1 8 9 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 141182708499745 0 1 5 3 2 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 88376085874465 0 1 5 4 11 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 158847760483105 0 1 2 3 5 4 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_0 G b0_7))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 131955689559585 0 1 8 6 7 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · exact Or.inr (fast10 111633333501985 0 1 5 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 106135775364385 0 1 5 3 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 289206147105 0 1 8 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · exact Or.inr (fast10 130397894624545 0 1 5 3 2 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
            · exact Or.inr (fast10 53140177057825 0 1 11 8 9 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 130123167957025 0 1 5 4 9 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
    · rcases e34 G with r3_10|b3_10
      · rcases e8 G with r0_10|b0_10
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 7985787078945 0 1 8 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e30 G with r3_6|b3_6
            · rcases e35 G with r3_11|b3_11
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 9910184347425 0 1 8 4 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 10185061992225 0 1 8 9 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 94573149833505 0 1 8 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 150634504615425 0 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 57543982938145 0 1 11 10 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 113823767068705 0 1 5 4 8 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · rcases e48 G with r6_8|b6_8
                · rcases e5 G with r0_7|b0_7
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 131954353999905 0 1 8 6 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 131955689559585 0 1 8 6 7 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 150647924086305 0 1 8 6 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 94560466532385 0 1 6 4 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 10185380750625 0 1 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 10047623038785 0 9 8 1 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                                  · rcases e22 G with r2_6|b2_6
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 10185061992225 0 1 8 9 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 123834798990625 0 1 5 4 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 141465320949025 0 1 5 4 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 106135522858000 1 5 4 2 3 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                        · exact Or.inr (fast10 123697645249825 0 1 5 4 2 3 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 123800825128225 0 1 5 4 2 3 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                · exact Or.inr (fast10 57554299920640 2 3 11 10 9 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 176512252990480 1 5 4 2 3 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_1 G b1_11))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 6887097522465 0 1 8 9 3 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
          · exact Or.inr (fast10 169840190186785 0 1 5 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e3 G with r0_5|b0_5
        · rcases e53 G with r7_9|b7_9
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 289232412705 0 1 8 9 7 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e9 G with r0_11|b0_11
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 370568344065 0 2 3 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 186397388657680 1 5 4 2 3 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 184206855791905 0 1 5 4 2 3 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
          · rcases e9 G with r0_11|b0_11
            · rcases e15 G with r1_7|b1_7
              · rcases e48 G with r6_8|b6_8
                · rcases e22 G with r2_6|b2_6
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 370299912225 0 1 7 3 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 370299896865 0 1 7 2 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 14086067745 0 1 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 167140598506785 0 1 8 6 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 186261996524560 1 5 4 2 3 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186093788170000 1 5 4 9 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 74240499523840 2 3 10 11 8 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
              · exact Or.inr (fast10 130397893776400 1 5 4 2 3 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_1 G b1_7))
            · exact Or.inr (fast10 184206855791905 0 1 5 4 2 3 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 59734416259105 0 1 11 8 9 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_50 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r1_8 : G.red 1 8) (b4_9 : G.blue 4 9) (b5_8 : G.blue 5 8) (_b5_9 : G.blue 5 9) (r6_10 : G.red 6 10) (b8_11 : G.blue 8 11) (b9_10 : G.blue 9 10) (_r0_3 : G.red 0 3) (b9_11 : G.blue 9 11) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e8 G with r0_10|b0_10
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 150922550341665 0 1 8 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e38 G with r4_8|b4_8
        · exact Or.inl (fast9 150647672696865 0 1 8 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e29 G with r3_5|b3_5
          · rcases e5 G with r0_7|b0_7
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57174696298785 0 1 11 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 73669835969025 0 2 10 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 186180224354320 1 5 4 8 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 113823767068705 0 1 5 4 8 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 113823767077120 2 3 5 4 8 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 130030218807585 0 1 8 9 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 129756414642465 0 1 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
        · exact Or.inr (fast10 169704730918945 0 1 5 4 9 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e4 G with r0_6|b0_6
    · rcases e14 G with r1_6|b1_6
      · rcases e5 G with r0_7|b0_7
        · rcases e48 G with r6_8|b6_8
          · rcases e8 G with r0_10|b0_10
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 150647387219745 0 1 8 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 15374583585 0 1 8 6 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 150660020449905 0 2 3 7 6 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 14836730145 0 1 8 6 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 15373600545 0 1 8 6 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 113249752549665 0 1 6 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 113263991884065 0 1 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 5052576051825 0 2 3 10 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167415224758305 0 1 8 9 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 186398097605665 0 1 7 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 132602823730465 0 1 5 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 7250827560225 0 1 7 3 2 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 413248603425 0 1 7 3 2 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e22 G with r2_6|b2_6
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 653763428385 0 1 7 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e51 G with r6_11|b6_11
                                                  · rcases e46 G with r5_10|b5_10
                                                    · exact Or.inl (fast9 9896519484705 0 1 7 3 2 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                    · rcases e30 G with r3_6|b3_6
                                                      · rcases e33 G with r3_9|b3_9
                                                        · exact Or.inl (fast9 370298929185 0 1 7 3 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e56 G with r8_10|b8_10
                                                          · exact Or.inl (fast9 167156738180385 0 1 7 3 2 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                          · exact Or.inr (fast10 186333937231120 1 5 4 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                                      · exact Or.inr (fast10 176511430911760 1 5 4 7 6 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_1 G b1_11))
                                                  · exact Or.inr (fast10 134794699874560 2 3 5 4 7 6 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_2 G b2_10))
                                              · exact Or.inr (fast10 109150595457280 2 3 10 9 8 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                                          · exact Or.inr (fast10 130395210929185 0 1 5 2 3 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 113548737087760 1 5 4 9 8 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_1 G b1_7))
                                    · exact Or.inr (fast10 184206855791905 0 1 5 4 2 3 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 149095498147105 0 1 5 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 141464683443745 0 1 5 4 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e7 G with r0_9|b0_9
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 113263991884065 0 1 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 653965873185 0 1 6 7 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 113266928224545 0 1 6 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 7713818249505 0 1 6 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 7251029348385 0 1 6 7 3 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 59737249358080 2 3 11 8 9 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
                                · exact Or.inr (fast10 57546816037120 2 3 11 10 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
                            · exact Or.inr (fast10 141464750290465 0 1 5 6 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 74103914963200 2 3 10 11 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 167152694866545 0 2 3 7 6 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 169601365411600 1 5 4 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 176267440986145 0 1 5 4 9 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
            · rcases e20 G with r2_4|b2_4
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 289256531745 0 1 8 9 7 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                · exact Or.inr (fast10 169670002116385 0 1 5 4 9 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 134793257051425 0 1 5 4 2 3 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 57555404857600 2 3 11 10 9 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
        · exact Or.inr (fast10 123517357295905 0 1 5 4 9 8 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
      · exact Or.inr (fast10 105852055025680 1 5 4 9 8 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
    · exact Or.inr (fast10 105899300780065 0 1 5 4 9 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_51 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r1_8 : G.red 1 8) (b4_9 : G.blue 4 9) (b5_8 : G.blue 5 8) (b5_9 : G.blue 5 9) (r6_10 : G.red 6 10) (b8_11 : G.blue 8 11) (b9_10 : G.blue 9 10) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e26 G with r2_10|b2_10
    · rcases e24 G with r2_8|b2_8
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 14622938145 0 1 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 111052620794145 0 1 4 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 132230852643105 0 1 8 9 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e5 G with r0_7|b0_7
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 113265132721185 0 1 8 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 131956041864225 0 1 8 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e21 G with r2_5|b2_5
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 289214499105 0 1 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · exact Or.inr (fast10 113823516393505 0 1 4 5 8 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 123798309528865 0 1 4 5 2 3 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                    · exact Or.inr (fast10 436061055265 0 1 4 5 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 113823768051745 0 1 4 5 8 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 130120332650785 0 1 5 4 9 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 132310765971745 0 1 5 4 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
  · rcases e22 G with r2_6|b2_6
    · rcases e12 G with r1_4|b1_4
      · rcases e24 G with r2_8|b2_8
        · rcases e26 G with r2_10|b2_10
          · rcases e30 G with r3_6|b3_6
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 111566137788705 0 1 4 6 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 94558121855265 0 1 4 5 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e4 G with r0_6|b0_6
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 8797590611745 0 1 4 5 7 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 75868601021985 0 1 4 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 131942804842785 0 1 4 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 579975992865 0 1 4 5 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 589820028705 0 1 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 167127176931105 0 1 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e20 G with r2_4|b2_4
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 14622938145 0 1 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e27 G with r2_11|b2_11
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 92361275438625 0 1 4 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                · rcases e10 G with r1_2|b1_2
                                                  · rcases e21 G with r2_5|b2_5
                                                    · exact Or.inl (fast9 590141871120 1 4 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                                                    · exact Or.inr (fast10 113911126316065 0 1 5 2 3 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 167649759085345 0 1 2 3 5 4 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 3888673608720 1 4 10 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                                                · exact Or.inr (fast10 113911126312225 0 1 5 3 2 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 132602823853345 0 1 5 3 2 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 132604434072865 0 1 5 3 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 132603949637665 0 1 6 7 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 148435479259425 0 1 4 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 150978673549345 0 1 5 4 9 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                · exact Or.inr (fast10 141083068901665 0 1 5 4 9 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 581230094625 0 1 4 6 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 148724422877185 0 3 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e37 G with r4_7|b4_7
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 14655378465 0 1 8 2 3 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 148711537976065 0 3 2 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 106134282479905 0 1 5 4 7 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 106134349326625 0 1 5 6 7 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 123516971425825 0 1 5 4 9 8 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
          · exact Or.inr (fast10 132310765971745 0 1 5 4 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 130120332650785 0 1 5 4 9 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
      · rcases e23 G with r2_7|b2_7
        · rcases e30 G with r3_6|b3_6
          · rcases e25 G with r2_9|b2_9
            · rcases e27 G with r2_11|b2_11
              · rcases e4 G with r0_6|b0_6
                · rcases e26 G with r2_10|b2_10
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 88250991539745 0 1 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 287890236705 0 1 8 9 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 6887131084065 0 1 8 9 2 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 131955504993825 0 1 8 7 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · exact Or.inr (fast10 151004343672865 0 1 4 5 9 8 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                          · exact Or.inr (fast10 150978674532385 0 1 4 5 9 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                  · exact Or.inr (fast10 132310766954785 0 1 4 5 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 148870449528865 0 1 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148867865880865 0 1 4 5 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 113820932745505 0 1 4 5 8 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 123516972408865 0 1 4 5 9 8 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
        · exact Or.inr (fast10 123516821416225 0 1 4 5 9 8 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 105851485464865 0 1 5 9 8 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))

theorem b910_52 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r1_8 : G.red 1 8) (b4_9 : G.blue 4 9) (b5_8 : G.blue 5 8) (b5_9 : G.blue 5 9) (b6_10 : G.blue 6 10) (r0_11 : G.red 0 11) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 158619131738145 0 1 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
  · rcases e38 G with r4_8|b4_8
    · exact Or.inl (fast9 158344254093345 0 1 8 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
    · rcases e5 G with r0_7|b0_7
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 167126932795905 0 2 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e35 G with r3_11|b3_11
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 111340853167905 0 1 8 9 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
            · rcases e11 G with r1_3|b1_3
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 87963487122465 0 1 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 94560550597665 0 1 3 2 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 158330839775265 0 1 3 7 6 4 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_0 G r0_11))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 158618880079905 0 1 8 9 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150922198017825 0 1 8 9 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 130031477098785 0 1 8 9 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 141026694465825 0 1 8 9 7 6 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                              · exact Or.inr (fast10 111704644460800 2 3 6 7 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e28 G with r3_4|b3_4
                          · rcases e15 G with r1_7|b1_7
                            · rcases e4 G with r0_6|b0_6
                              · rcases e56 G with r8_10|b8_10
                                · exact Or.inl (fast9 92372013184545 0 1 8 10 11 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 88248844580385 0 1 8 9 11 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150633965774625 0 1 7 6 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 158343717353505 0 1 8 7 6 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 169897752789025 0 1 5 4 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 76448710131745 0 1 5 11 10 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 57176342680065 0 2 11 10 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 70384179701025 0 1 8 11 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 111633332454160 1 5 2 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                              · exact Or.inr (fast10 167496017969185 0 1 7 6 9 8 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                          · exact Or.inr (fast10 167488283418880 2 3 4 8 9 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e25 G with r2_9|b2_9
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 158764053333825 0 7 6 1 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 370500151585 0 1 6 7 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 6049297115425 0 1 5 4 10 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 57681419544865 0 1 11 10 4 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
              · rcases e26 G with r2_10|b2_10
                · rcases e22 G with r2_6|b2_6
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 88251243194145 0 1 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e15 G with r1_7|b1_7
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 167415140865825 0 1 8 9 3 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 105554080453665 0 1 7 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 158619416954145 0 1 8 9 2 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 158330584925985 0 1 7 5 4 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 150647672435745 0 1 8 2 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 113613035545360 1 3 2 8 9 11 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_1 G b1_5))
                                  · exact Or.inr (fast10 169694166725665 0 1 3 2 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 158330553468705 0 1 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 10475598656545 0 1 3 2 5 4 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 290319697185 0 1 8 9 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 9095288857360 1 3 2 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                          · exact Or.inr (fast10 9305739043600 1 3 2 5 4 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 7113634554640 1 3 2 7 6 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 73669017096705 0 2 10 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 7112560817185 0 1 3 2 6 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                · rcases e53 G with r7_9|b7_9
                  · rcases e3 G with r0_5|b0_5
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 123434507995425 0 1 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 92874484556560 1 3 2 10 11 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                    · exact Or.inr (fast10 6013065966625 0 1 3 2 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 4915148170000 1 3 2 10 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
          · rcases e25 G with r2_9|b2_9
            · rcases e15 G with r1_7|b1_7
              · rcases e1 G with r0_3|b0_3
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 129743244859425 0 1 7 6 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 105554080449825 0 1 7 3 2 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 167415409304865 0 1 8 9 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 289776690465 0 1 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 76456444690465 0 1 5 11 10 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 15441806625 0 1 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 92875178153505 0 1 7 10 11 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                          · exact Or.inr (fast10 57691454644480 2 3 11 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                      · exact Or.inr (fast10 151002631401505 0 1 5 4 9 8 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                · exact Or.inr (fast10 167559680008225 0 1 5 4 8 9 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 289776690465 0 1 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 290319697185 0 1 8 9 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 111051556943905 0 1 7 6 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e52 G with r7_8|b7_8
              · rcases e14 G with r1_6|b1_6
                · rcases e8 G with r0_10|b0_10
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 148868985522465 0 1 6 7 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 150634485802785 0 1 6 4 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 57902157472000 2 3 11 10 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 169758585816865 0 1 5 4 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 150994040354320 1 5 4 8 9 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_1 G b1_6))
              · exact Or.inr (fast10 57894168305920 2 3 11 10 5 4 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9))
      · rcases e41 G with r4_11|b4_11
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 70383609153825 0 1 8 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 132313601277985 0 1 5 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 132305011474465 0 1 5 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))

theorem b910_53 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r1_8 : G.red 1 8) (b4_9 : G.blue 4 9) (b5_8 : G.blue 5 8) (b5_9 : G.blue 5 9) (b6_10 : G.blue 6 10) (r0_11 : G.red 0 11) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e5 G with r0_7|b0_7
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 167126932795905 0 2 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e32 G with r3_8|b3_8
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 167140095639585 0 1 8 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e52 G with r7_8|b7_8
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 158344011005985 0 1 8 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 158619165806625 0 1 8 9 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 15441806625 0 1 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 358220316705 0 1 8 3 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 167487350007585 0 1 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e11 G with r1_3|b1_3
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 167633731203105 0 1 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 582341701665 0 1 3 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 167152694866545 0 2 3 7 6 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 297259206945 0 1 7 9 8 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 74255700550945 0 1 10 11 2 3 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                              · exact Or.inr (fast10 111639095882785 0 1 3 2 10 11 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 167423999226465 0 2 3 9 8 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 289206143265 0 1 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 186189101605120 2 3 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                                · exact Or.inr (fast10 6077490476065 0 1 3 2 10 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e14 G with r1_6|b1_6
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 167568199667745 0 1 6 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 434925760545 0 1 6 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 167560683221025 0 1 6 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 179664195232000 2 3 10 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_2 G b2_11))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 516268845345 0 1 7 6 4 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · exact Or.inr (fast10 92941383304720 1 5 4 10 11 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                            · exact Or.inr (fast10 148794850584865 0 1 5 8 9 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 186253274456320 2 3 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 289500844065 0 1 8 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 111639968284705 0 1 7 6 10 11 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 290319716385 0 1 8 9 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 186188848963840 2 3 5 4 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e53 G with r7_9|b7_9
          · rcases e2 G with r0_4|b0_4
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 298366612065 0 2 3 9 8 1 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · exact Or.inr (fast10 132167571101200 1 5 9 8 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 93011815593505 0 1 5 10 11 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
          · exact Or.inr (fast10 186244684652800 2 3 8 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 158619165806625 0 1 8 9 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
      · exact Or.inr (fast10 132305011474465 0 1 5 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
  · rcases e15 G with r1_7|b1_7
    · rcases e52 G with r7_8|b7_8
      · rcases e4 G with r0_6|b0_6
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 167139817685025 0 1 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 167140095639585 0 1 8 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 158344011005985 0 1 8 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                · rcases e2 G with r0_4|b0_4
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 18144056865 0 1 7 8 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 167633647317585 0 2 3 7 1 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 167422925498145 0 1 7 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 435805565505 0 2 3 1 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 18917896785 0 2 3 8 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 95146421466145 0 1 3 2 11 10 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                              · exact Or.inr (fast10 9279970358305 0 1 3 2 5 4 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e10 G with r1_2|b1_2
                            · rcases e56 G with r8_10|b8_10
                              · exact Or.inl (fast9 167156704960545 0 1 7 6 4 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 654815085345 0 1 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 92360957068065 0 1 2 10 11 6 7 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_0 G r0_4))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 158331694301985 0 1 2 3 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 130430727657505 0 1 5 7 6 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 167139810373665 0 1 8 7 6 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 130432120149025 0 1 5 2 3 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 18917896785 0 2 3 8 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 9141429551905 0 1 2 3 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 186253274456320 2 3 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 150993874085665 0 1 5 8 9 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
            · rcases e53 G with r7_9|b7_9
              · rcases e2 G with r0_4|b0_4
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 167633647317585 0 2 3 7 1 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167414872434465 0 1 8 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e14 G with r1_6|b1_6
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 581487036705 0 1 6 4 5 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e56 G with r8_10|b8_10
                              · exact Or.inl (fast9 167157498642465 0 1 6 4 5 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 158911161434145 0 1 6 4 5 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 40858056225 0 1 6 4 5 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 590345429025 0 1 6 4 5 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e8 G with r0_10|b0_10
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 150647143268385 0 1 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 150922204741665 0 1 8 9 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e1 G with r0_3|b0_3
                                                  · rcases e7 G with r0_9|b0_9
                                                    · rcases e34 G with r3_10|b3_10
                                                      · exact Or.inl (fast9 9897271133985 0 1 6 4 5 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                      · rcases e35 G with r3_11|b3_11
                                                        · exact Or.inl (fast9 158331340883745 0 1 6 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                        · rcases e55 G with r7_11|b7_11
                                                          · rcases e40 G with r4_10|b4_10
                                                            · exact Or.inl (fast9 111052604086305 0 1 6 4 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                                            · rcases e3 G with r0_5|b0_5
                                                              · rcases e28 G with r3_4|b3_4
                                                                · exact Or.inl (fast9 654764693025 0 1 6 4 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                                                · rcases e20 G with r2_4|b2_4
                                                                  · exact Or.inl (fast9 654764696865 0 1 6 4 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e49 G with r6_9|b6_9
                                                                    · exact Or.inl (fast9 290001914145 0 1 8 9 6 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                                                                    · rcases e54 G with r7_10|b7_10
                                                                      · rcases e24 G with r2_8|b2_8
                                                                        · exact Or.inl (fast9 654501480225 0 1 6 4 5 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                        · rcases e19 G with r1_11|b1_11
                                                                          · exact Or.inl (fast9 151003533947505 0 2 3 7 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                                          · exact Or.inr (fast10 186324407768080 1 5 4 2 3 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_1 G b1_11))
                                                                      · exact Or.inr (fast10 186253526114560 2 3 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 435679732545 0 3 2 1 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                                · exact Or.inr (fast10 167559570080545 0 1 2 3 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 183990362579200 2 3 5 4 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
                                                    · exact Or.inr (fast10 95283852904225 0 1 5 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 148803440388385 0 1 5 4 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 97202243641600 2 3 5 4 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                                          · exact Or.inr (fast10 169694161303585 0 1 5 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 184272723124480 2 3 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                                  · exact Or.inr (fast10 151019643496225 0 1 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                          · exact Or.inr (fast10 150929615841040 1 5 4 9 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_1 G b1_6))
                        · exact Or.inr (fast10 9142529189665 0 1 5 4 9 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 93011815593505 0 1 5 10 11 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
              · exact Or.inr (fast10 186244684652800 2 3 8 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
        · exact Or.inr (fast10 150976861595425 0 1 5 4 9 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
      · exact Or.inr (fast10 186051412107520 2 3 9 4 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
    · exact Or.inr (fast10 132219110905360 1 5 4 9 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))

theorem b910_54 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r1_8 : G.red 1 8) (b4_9 : G.blue 4 9) (b5_8 : G.blue 5 8) (b5_9 : G.blue 5 9) (b6_10 : G.blue 6 10) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e33 G with r3_9|b3_9
    · rcases e37 G with r4_7|b4_7
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 289500844065 0 1 8 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · rcases e23 G with r2_7|b2_7
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 14050298145 0 1 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e22 G with r2_6|b2_6
              · rcases e53 G with r7_9|b7_9
                · rcases e46 G with r5_10|b5_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 75879328188705 0 1 8 11 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3300519151905 0 1 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 8810143287585 0 1 8 7 6 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                        · exact Or.inr (fast10 179808812618785 0 1 10 2 3 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 92372002605345 0 1 8 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73669549623585 0 1 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 140751538620705 0 1 8 7 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (fast10 179581180348705 0 1 10 8 9 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 290028344865 0 1 8 9 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 289222854945 0 1 8 9 7 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 75881452538145 0 1 8 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 76361834203425 0 1 8 11 10 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 508198947105 0 1 6 4 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 111704641503265 0 1 6 7 10 11 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                · exact Or.inr (fast10 186324274922785 0 1 5 3 2 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 289245956385 0 1 8 9 7 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                              · exact Or.inr (fast10 130396368535585 0 1 5 7 6 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                            · exact Or.inr (fast10 176511150149665 0 1 7 6 3 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · rcases e27 G with r2_11|b2_11
                  · rcases e11 G with r1_3|b1_3
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 148435150125345 0 1 3 7 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 140738653731105 0 1 3 7 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 148435227785505 0 1 3 7 6 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 508198947105 0 1 6 4 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186187964219425 0 1 6 7 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186231799754785 0 1 3 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 290028149025 0 1 8 9 3 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186253274456320 2 3 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e57 G with r8_11|b8_11
                · rcases e17 G with r1_9|b1_9
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 75881452538145 0 1 8 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 289382291745 0 1 8 9 3 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 75881341454625 0 1 8 11 10 5 4 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 70383899642145 0 1 8 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 290028149025 0 1 8 9 3 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 113548197902625 0 1 3 9 8 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 185819733448225 0 1 5 4 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186324277015585 0 1 3 2 5 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 148797434241280 2 3 5 8 9 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                  · exact Or.inr (fast10 186023763273505 0 1 9 4 5 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 508198947105 0 1 6 4 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 176510328067105 0 1 6 2 3 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
          · rcases e34 G with r3_10|b3_10
            · rcases e25 G with r2_9|b2_9
              · rcases e28 G with r3_4|b3_4
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 74321998782720 2 3 10 11 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 581515360545 0 1 3 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 289726171425 0 1 8 9 6 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 176404349596705 0 1 3 2 7 6 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 185819481789985 0 1 5 4 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186163079153185 0 1 5 4 9 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 289726171425 0 1 8 9 6 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 186094040680225 0 1 5 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186180259151905 0 1 5 8 9 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e22 G with r2_6|b2_6
      · rcases e27 G with r2_11|b2_11
        · rcases e37 G with r4_7|b4_7
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 148448035014945 0 1 8 7 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e30 G with r3_6|b3_6
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 167633966342400 2 3 6 4 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 14086067745 0 1 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 140751538620705 0 1 8 7 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 289222854945 0 1 8 9 7 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 148461249038625 0 1 4 6 7 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 14051404065 0 1 8 7 6 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186231798648865 0 1 5 4 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186231798387745 0 1 5 2 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186253274447905 0 1 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186094359434785 0 1 5 9 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e12 G with r1_4|b1_4
                · rcases e25 G with r2_9|b2_9
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 111640209131280 1 4 6 7 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_1 G r1_8))
                    · exact Or.inr (fast10 186163330834465 0 1 5 4 9 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186161200133665 0 1 5 4 9 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186251395428385 0 1 4 5 8 9 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186180259151905 0 1 5 8 9 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e37 G with r4_7|b4_7
          · rcases e53 G with r7_9|b7_9
            · rcases e4 G with r0_6|b0_6
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 14116288545 0 1 8 7 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                · rcases e56 G with r8_10|b8_10
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 92372002605345 0 1 8 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 92373741111585 0 1 8 10 11 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 111068810606625 0 1 7 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 6894386675745 0 1 7 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 289245956385 0 1 8 9 7 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 289256531745 0 1 8 9 7 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                  · exact Or.inr (fast10 167350839681280 2 3 9 8 5 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
                              · exact Or.inr (fast10 132287831498785 0 1 5 4 9 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 132219110905360 1 5 4 9 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 289256531745 0 1 8 9 7 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 186332864726305 0 1 5 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 150976861595425 0 1 5 4 9 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
            · rcases e40 G with r4_10|b4_10
              · rcases e1 G with r0_3|b0_3
                · rcases e12 G with r1_4|b1_4
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 92386625816865 0 1 4 10 11 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 4769292978465 0 1 4 10 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 14050301985 0 1 8 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 186231798387745 0 1 5 2 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186253274447905 0 1 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 148710393686305 0 1 5 9 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 14086067745 0 1 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e11 G with r1_3|b1_3
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 14050298145 0 1 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e57 G with r8_11|b8_11
                        · rcases e17 G with r1_9|b1_9
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 224798349345 0 1 9 8 7 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 148794850584865 0 1 5 8 9 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 129949698660385 0 1 9 7 6 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 182009812221985 0 1 5 4 10 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186162194440225 0 1 6 7 9 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 95146421466145 0 1 3 2 11 10 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
          · exact Or.inr (fast10 186180259151905 0 1 5 8 9 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186161200129825 0 1 5 4 9 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 186188848955425 0 1 5 4 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_55 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (r5_10 : G.red 5 10) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (r2_9 : G.red 2 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r4_7 : G.red 4 7) (b8_11 : G.blue 8 11) (_b1_11 : G.blue 1 11) (r6_9 : G.red 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · exact Or.inl (fast9 57795098845440 2 3 11 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_2 G r2_9))
  · rcases e4 G with r0_6|b0_6
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 581051953665 0 2 3 7 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
      · rcases e28 G with r3_4|b3_4
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 129744676073985 0 2 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 57176908788225 0 2 11 10 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e43 G with r5_7|b5_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 590144090625 0 2 3 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 208464663585 0 1 9 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 551253403425 0 1 4 5 7 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 3953102496000 2 3 10 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 5018540716545 0 2 3 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e29 G with r3_5|b3_5
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 94560306082305 0 2 3 4 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 551489386785 0 1 3 4 5 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 581587710465 0 2 3 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e42 G with r5_6|b5_6
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e38 G with r4_8|b4_8
                                                · exact Or.inl (fast9 581050970625 0 2 3 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                · rcases e15 G with r1_7|b1_7
                                                  · exact Or.inl (fast9 6598033953825 0 1 7 2 3 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                  · rcases e30 G with r3_6|b3_6
                                                    · rcases e8 G with r0_10|b0_10
                                                      · rcases e14 G with r1_6|b1_6
                                                        · exact Or.inl (fast9 9897274463265 0 1 6 2 3 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                        · rcases e58 G with r9_10|b9_10
                                                          · exact Or.inl (fast9 10447094034945 0 2 3 4 5 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_0 G r0_10))
                                                          · exact Or.inr (fast10 151343746711585 0 1 4 5 8 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 169475120068705 0 9 8 4 5 1 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 106280383885345 0 1 3 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 111776532739105 0 1 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 88006437778465 0 1 3 2 11 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                          · exact Or.inr (fast10 123190556111905 0 1 3 2 5 4 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                                        · exact Or.inr (fast10 175953628705825 0 1 3 2 6 7 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 175953377047585 0 1 3 2 7 6 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 123190554875425 0 1 4 5 3 2 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 106280979223585 0 1 4 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 551253403425 0 1 4 5 7 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 10172185915905 0 2 3 9 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 9896737592865 0 1 6 7 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 141100852602640 1 4 5 8 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                          · exact Or.inr (fast10 134574214715425 0 1 4 5 8 9 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 184271280301345 0 1 5 4 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
              · rcases e14 G with r1_6|b1_6
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 4399981562145 0 1 6 10 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 580945074465 0 1 6 7 3 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · exact Or.inr (fast10 179874646392865 0 1 10 6 7 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                · rcases e20 G with r2_4|b2_4
                  · rcases e32 G with r3_8|b3_8
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 225643549185 0 2 9 8 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 10185070813440 2 3 8 9 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_2 G r2_10))
                        · exact Or.inr (fast10 149096337790480 1 6 7 5 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 10309087998465 0 2 3 7 6 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 176438386266145 0 1 6 7 5 4 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 169351689828385 0 1 6 7 5 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 141399756731920 1 6 7 5 4 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
        · rcases e26 G with r2_10|b2_10
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 6598033949985 0 1 7 3 2 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e22 G with r2_6|b2_6
              · rcases e48 G with r6_8|b6_8
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 10192872218880 2 3 7 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 167277508296960 2 9 8 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                    · exact Or.inr (fast10 176219025279265 0 1 7 9 8 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                · rcases e27 G with r2_11|b2_11
                  · rcases e45 G with r5_9|b5_9
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 111053128304385 0 6 4 5 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 106071351119905 0 1 5 4 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 176356532457505 0 1 7 6 8 9 5 4 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 175944214481185 0 1 7 6 8 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 175961396438305 0 1 7 6 2 3 4 5 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 184271280297505 0 1 5 4 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
    · rcases e38 G with r4_8|b4_8
      · rcases e52 G with r7_8|b7_8
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 10265853108480 2 3 7 6 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10))
          · rcases e28 G with r3_4|b3_4
            · rcases e43 G with r5_7|b5_7
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 167264338202880 2 9 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 208111241505 0 1 9 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 111671167361280 2 3 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
                    · exact Or.inr (fast10 146460968515105 0 1 9 8 10 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e29 G with r3_5|b3_5
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 5052864733440 2 3 5 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 94848355336225 0 1 8 9 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 75881779328545 0 1 8 11 10 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 184271280297505 0 1 5 4 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 10265853108480 2 3 7 6 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10))
          · exact Or.inr (fast10 109369630938145 0 1 10 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
      · rcases e23 G with r2_7|b2_7
        · rcases e53 G with r7_9|b7_9
          · rcases e26 G with r2_10|b2_10
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 10257296728320 2 3 7 8 9 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
              · rcases e29 G with r3_5|b3_5
                · rcases e39 G with r4_9|b4_9
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 151046872899840 2 3 5 4 7 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 550886660385 0 1 6 7 3 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 7902813587745 0 1 9 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 167470244962560 2 3 7 6 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 482489152545 0 1 3 2 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 590394765825 0 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 131942562804225 0 2 3 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 363052020225 0 2 3 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 87997877089825 0 1 5 4 11 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 175954229343265 0 1 3 2 5 4 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 87989292577825 0 1 3 2 11 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 111671167361280 2 3 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
                                    · exact Or.inr (fast10 148797432987745 0 5 4 8 9 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 123182249170465 0 1 5 4 3 2 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 123182249174305 0 1 5 4 2 3 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e20 G with r2_4|b2_4
                            · rcases e24 G with r2_8|b2_8
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 151047376216320 2 3 5 4 6 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 588533613345 0 1 2 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 10111804719360 2 8 9 3 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
                                      · exact Or.inr (fast10 167559730327585 0 1 5 4 8 9 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 146744436343585 0 1 2 3 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 167147413468705 0 1 5 4 8 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                            · exact Or.inr (fast10 7733528257825 0 1 5 4 2 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 129779318674465 0 1 5 2 3 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 113630241882145 0 1 5 4 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 73704229261345 0 1 10 11 3 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e29 G with r3_5|b3_5
              · rcases e52 G with r7_8|b7_8
                · rcases e54 G with r7_10|b7_10
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 7251839688960 2 3 6 4 5 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
                    · exact Or.inr (fast10 113271343716385 0 1 5 4 8 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 132377774129185 0 1 5 4 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 109369630938145 0 1 10 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 179873237128225 0 1 10 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 130316189827105 0 1 5 4 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 105577178232865 0 1 5 4 8 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_56 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (r5_10 : G.red 5 10) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (r2_9 : G.red 2 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r4_7 : G.red 4 7) (b8_11 : G.blue 8 11) (b1_11 : G.blue 1 11) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e5 G with r0_7|b0_7
    · rcases e22 G with r2_6|b2_6
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 5500112693025 0 1 4 5 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e29 G with r3_5|b3_5
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 208715338785 0 1 9 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 6086509946625 0 7 4 5 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e55 G with r7_11|b7_11
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 148659830587905 0 2 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 148436542313505 0 1 6 2 3 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 148436559405825 0 3 2 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 57177161552385 0 2 11 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 148804309395745 0 1 7 6 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 186334308401185 0 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 436060072225 0 1 5 4 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 225895207425 0 2 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 57177161552385 0 2 11 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e42 G with r5_6|b5_6
                          · rcases e39 G with r4_9|b4_9
                            · rcases e54 G with r7_10|b7_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 6599543903265 0 1 6 2 3 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_0 G r0_7))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 444936303105 0 2 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 436346499585 0 2 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 10308513269505 0 7 6 5 4 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169760851689505 0 1 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 129992889505825 0 1 9 6 7 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 151021623181345 0 1 5 4 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                          · exact Or.inr (fast10 123189950912545 0 1 4 5 6 7 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 186334308401185 0 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176431216940065 0 1 4 2 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
          · rcases e23 G with r2_7|b2_7
            · rcases e27 G with r2_11|b2_11
              · rcases e30 G with r3_6|b3_6
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 6151238795520 2 6 7 3 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 94560423785505 0 1 3 2 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_0 G r0_7))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 148436559409665 0 2 3 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · exact Or.inr (fast10 176431221256225 0 1 3 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186332966244385 0 1 4 5 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 106135775495440 1 4 5 3 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 176542353413665 0 1 4 5 3 2 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_0 G b0_11))
      · rcases e28 G with r3_4|b3_4
        · rcases e29 G with r3_5|b3_5
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 3953354154240 2 3 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e20 G with r2_4|b2_4
              · rcases e11 G with r1_3|b1_3
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 371901084705 0 1 3 2 9 8 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 129744927731745 0 1 3 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 371917796385 0 1 3 2 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 75868859215905 0 1 3 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 175945066780705 0 1 5 4 8 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 111053229208065 0 2 3 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 141245714866960 1 3 2 6 7 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
              · exact Or.inr (fast10 176576678593825 0 1 5 4 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 186332964996385 0 1 5 3 2 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 176510391834145 0 1 5 4 3 2 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
    · rcases e38 G with r4_8|b4_8
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 6151238795520 2 6 7 3 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e28 G with r3_4|b3_4
          · rcases e35 G with r3_11|b3_11
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 3952817414400 2 3 10 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 580978620705 0 1 3 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 167560153927680 3 7 6 4 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11))
                  · exact Or.inr (fast10 176511972815905 0 1 3 2 6 7 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 109215263782945 0 1 10 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 176510391834145 0 1 5 4 3 2 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 130316441485345 0 1 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
  · rcases e23 G with r2_7|b2_7
    · rcases e38 G with r4_8|b4_8
      · rcases e5 G with r0_7|b0_7
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 148659830587905 0 2 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
          · rcases e10 G with r1_2|b1_2
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 298910614305 0 1 2 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 298618098465 0 1 2 9 8 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                · rcases e20 G with r2_4|b2_4
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 75868859204385 0 1 2 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 148803507235105 0 1 5 6 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 184271280301345 0 1 5 4 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 181928774877985 0 1 2 3 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
        · rcases e27 G with r2_11|b2_11
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 167277541720320 2 9 8 4 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 167422664782080 2 7 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e20 G with r2_4|b2_4
                · rcases e28 G with r3_4|b3_4
                  · rcases e21 G with r2_5|b2_5
                    · rcases e22 G with r2_6|b2_6
                      · rcases e41 G with r4_11|b4_11
                        · rcases e29 G with r3_5|b3_5
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 4769967448320 2 3 5 10 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 9897056355105 0 1 2 3 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 93011932750080 2 3 5 10 11 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                                    · rcases e2 G with r0_4|b0_4
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 148434126984225 0 1 6 2 3 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 297972364065 0 1 2 9 8 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 186325683699745 0 1 5 6 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 57617130606625 0 1 11 10 3 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 92787022692385 0 1 8 10 11 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 111633330357025 0 1 2 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111633333501985 0 1 5 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 95110594588705 0 1 5 4 11 10 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186332931450145 0 1 5 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 7179728868385 0 1 5 2 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 7179729129505 0 1 5 4 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 186332864603425 0 1 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 109434307101985 0 1 10 3 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · rcases e5 G with r0_7|b0_7
        · rcases e27 G with r2_11|b2_11
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 148434948786465 0 1 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e3 G with r0_5|b0_5
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 73669831779585 0 5 10 11 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 186187705188385 0 1 7 6 9 8 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 113628538273825 0 1 7 6 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · rcases e30 G with r3_6|b3_6
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 148436559409665 0 2 3 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e8 G with r0_10|b0_10
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 10034746966785 0 9 2 3 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 130453343567905 0 1 5 4 8 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 169760850706465 0 1 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 176355773024545 0 1 5 4 8 9 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 130316441485345 0 1 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 186106922436385 0 1 8 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_57 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (r5_10 : G.red 5 10) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (r2_9 : G.red 2 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e32 G with r3_8|b3_8
    · rcases e50 G with r6_10|b6_10
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 57724483537185 0 1 11 10 5 4 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 167413621858560 2 3 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e45 G with r5_9|b5_9
              · rcases e4 G with r0_6|b0_6
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 94559232602625 0 2 3 7 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10256522883585 0 2 3 8 9 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 94575338729985 0 2 3 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 290066952705 0 2 8 9 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 442437503265 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 371670086145 0 2 4 5 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 169905735665185 0 1 6 7 4 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169904615675425 0 1 4 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 176575853324065 0 1 4 7 6 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 134728832538145 0 1 5 4 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e44 G with r5_8|b5_8
                  · rcases e28 G with r3_4|b3_4
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 111671167361280 2 3 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10402550526465 0 2 3 4 5 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 169905455628385 0 6 7 4 5 1 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 88251277276705 0 1 8 9 11 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_4 b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 74039237804065 0 1 10 11 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e30 G with r3_6|b3_6
                · rcases e4 G with r0_6|b0_6
                  · rcases e28 G with r3_4|b3_4
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 94575338729985 0 2 3 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 5051474407680 2 7 6 10 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 129742427949345 0 1 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186333991862305 0 1 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 176211507976225 0 1 8 9 5 4 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 179581179365665 0 1 10 8 9 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 92786770051105 0 1 8 10 11 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 141400073266960 1 5 4 7 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
      · exact Or.inr (fast10 184272723116065 0 1 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
    · rcases e27 G with r2_11|b2_11
      · rcases e4 G with r0_6|b0_6
        · rcases e23 G with r2_7|b2_7
          · rcases e50 G with r6_10|b6_10
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 57754581860865 0 2 11 10 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57176875206945 0 1 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 94781497147905 0 2 9 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 167496014373120 2 3 7 6 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 113249756988705 0 1 6 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 95146468181025 0 1 6 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 94764317279265 0 1 9 2 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 444584954145 0 1 6 4 5 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 167264904311040 2 9 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11))
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 76381755017505 0 1 6 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 131985791291425 0 1 5 4 7 6 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_0 G b0_8))
                                            · exact Or.inr (fast10 185844580517665 0 1 5 4 7 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 184271281284385 0 1 4 5 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 129742427953185 0 1 6 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e24 G with r2_8|b2_8
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 6599004686625 0 1 6 4 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 130332128223265 0 1 5 4 7 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 113627659217185 0 1 4 5 9 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 132375191464225 0 1 4 5 8 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e29 G with r3_5|b3_5
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 7216710562305 0 2 3 7 6 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 10034495308545 0 9 2 3 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169905741955105 0 1 6 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 176575826194465 0 1 6 7 4 5 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 167844157653025 0 1 6 7 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                        · exact Or.inr (fast10 176576141750305 0 1 5 4 7 6 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176575853327905 0 1 4 7 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 184272723116065 0 1 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 176576041088545 0 1 5 4 7 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
        · rcases e45 G with r5_9|b5_9
          · rcases e50 G with r6_10|b6_10
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 208142698785 0 1 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 186333705535585 0 6 7 4 5 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 184272723116065 0 1 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 92786770051105 0 1 8 10 11 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e30 G with r3_6|b3_6
        · rcases e3 G with r0_5|b0_5
          · rcases e48 G with r6_8|b6_8
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 370568344065 0 2 3 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · exact Or.inr (fast10 176365587695905 0 1 5 4 7 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 175953371498785 0 1 5 4 7 6 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
          · rcases e22 G with r2_6|b2_6
            · rcases e51 G with r6_11|b6_11
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 95177355567360 2 3 7 6 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                · exact Or.inr (fast10 74247110747425 0 1 10 11 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 105568277185825 0 1 8 3 2 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 88250969032225 0 1 8 9 11 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 176576141750305 0 1 5 4 7 6 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_58 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (r5_10 : G.red 5 10) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (b2_9 : G.blue 2 9) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · rcases e19 G with r1_11|b1_11
    · exact Or.inl (fast9 57176489363745 0 1 11 10 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 7697712122145 0 1 6 7 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
      · rcases e52 G with r7_8|b7_8
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 4438971789825 0 2 3 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
          · rcases e29 G with r3_5|b3_5
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 224688245025 0 1 9 8 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e35 G with r3_11|b3_11
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 151141310730240 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 94558813178145 0 1 7 3 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 4769430708480 2 3 5 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 92386763546880 2 3 5 10 11 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 113250830733825 0 2 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 132239512838400 2 3 5 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 57211000070400 2 3 11 10 5 4 7 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 r7_8 (r8_6 G r6_8) (r6_2 G r2_6))
                                        · exact Or.inr (fast10 113821810819105 0 1 7 6 8 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 149161365340225 0 4 5 1 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 132604518072385 0 4 5 1 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 167277256642560 3 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11))
                              · exact Or.inr (fast10 186034193188225 0 8 9 3 2 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 167277256642560 3 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11))
                        · exact Or.inr (fast10 186032221209985 0 8 9 3 2 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 4915864154625 0 2 3 10 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · exact Or.inr (fast10 111712686602305 0 7 6 1 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e22 G with r2_6|b2_6
                        · rcases e56 G with r8_10|b8_10
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 7723697801505 0 1 4 5 7 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 95139048464640 2 3 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 75893036294400 2 3 7 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
                                  · exact Or.inr (fast10 74191275054625 0 1 10 11 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_0 G b0_8))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 4421259375105 0 2 3 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 88511821211425 0 1 6 7 11 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 151019643500065 0 1 5 4 9 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e8 G with r0_10|b0_10
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 150634792169985 0 2 3 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 123807600239905 0 1 7 6 2 3 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 169540981917505 0 8 9 1 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 176403774871585 0 1 7 6 5 4 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 176404026529825 0 1 6 7 5 4 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
            · rcases e2 G with r0_4|b0_4
              · rcases e41 G with r4_11|b4_11
                · rcases e43 G with r5_7|b5_7
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 7921270874145 0 1 9 8 7 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 7697997203745 0 1 4 6 7 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 186032220230785 0 8 9 2 3 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 113250864280065 0 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 176211929097505 0 1 8 9 2 3 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 74328710674465 0 1 10 11 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 186259850020225 0 4 5 3 2 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e51 G with r6_11|b6_11
          · rcases e1 G with r0_3|b0_3
            · rcases e29 G with r3_5|b3_5
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 111052943757345 0 1 4 5 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 113250587150625 0 1 7 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 73668982444545 0 2 10 11 6 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e42 G with r5_6|b5_6
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 208143681825 0 1 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 590109684225 0 2 3 5 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 290034389505 0 2 8 9 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 92977560564225 0 2 3 10 11 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 74257386639360 3 5 10 11 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_3 G r3_8))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 111052944126465 0 2 3 5 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 186186835589185 0 4 5 1 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186325683669025 0 1 5 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 92360966418945 0 2 3 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 186115548184705 0 5 4 9 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 113250864280065 0 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 434925897505 0 1 6 7 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 186115545899905 0 3 2 9 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e28 G with r3_4|b3_4
            · rcases e29 G with r3_5|b3_5
              · rcases e20 G with r2_4|b2_4
                · rcases e1 G with r0_3|b0_3
                  · rcases e17 G with r1_9|b1_9
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 223429953825 0 1 9 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 94781338843425 0 1 9 8 11 10 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 76072468637985 0 1 9 11 10 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 5720904329505 0 1 9 8 10 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 4606755558945 0 1 9 10 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 225888917025 0 1 9 8 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 186389819844385 0 1 6 7 8 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 129948536047905 0 1 9 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 144399635871265 0 1 10 8 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148806275694625 0 1 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 94558813178145 0 1 7 3 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 75868607558145 0 2 3 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e21 G with r2_5|b2_5
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 132310765965825 0 2 5 4 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 76454719598625 0 1 3 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 94559081609505 0 1 3 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 8797258397985 0 1 3 7 6 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                        · rcases e33 G with r3_9|b3_9
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 94832885774625 0 1 3 9 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e42 G with r5_6|b5_6
                                                  · exact Or.inl (fast9 167277541724160 3 9 8 4 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_3 G r3_11))
                                                  · exact Or.inr (fast10 186325683669025 0 1 5 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 149096367150625 0 1 7 6 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 167559730300705 0 1 5 4 8 9 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 186252380895265 0 1 6 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186179081238145 0 6 7 8 9 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 186188848694305 0 1 5 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176366544946465 0 1 4 5 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 186179055519265 0 1 7 8 9 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186179088941185 0 6 7 8 9 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 5052576510465 0 2 3 10 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 132375190475265 0 2 5 4 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 10331409887745 0 2 3 4 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 10402549543425 0 2 3 5 4 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_0 G r0_10))
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 6636889977345 0 2 3 7 6 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 74193815229985 0 1 10 11 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 169759706482465 0 1 6 7 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 106281233830945 0 1 5 2 3 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 141101103281680 1 5 4 8 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 179728610793505 0 1 10 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 74248794188065 0 1 10 11 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 176366543963425 0 1 5 4 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 176366543717665 0 1 5 3 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176366542865680 1 5 4 3 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_1 G b1_11))
  · rcases e51 G with r6_11|b6_11
    · rcases e29 G with r3_5|b3_5
      · rcases e6 G with r0_8|b0_8
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 111639206572545 0 2 3 5 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 131980155236865 0 2 3 5 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e49 G with r6_9|b6_9
          · rcases e28 G with r3_4|b3_4
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 7902813587745 0 1 9 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 92868336291840 3 4 5 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 60473213290785 0 1 11 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 111639206764800 2 3 4 5 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_2 G r2_8))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e35 G with r3_11|b3_11
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 94558059186465 0 1 6 3 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 92874483114240 2 3 4 10 11 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 111052942774785 0 2 5 4 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 580951320865 0 1 6 7 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 176502811724065 0 1 6 7 4 5 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_0 G b0_11))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 92874483114240 2 3 4 10 11 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                · exact Or.inr (fast10 176429477435425 0 1 7 4 5 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 175961961429025 0 1 5 4 7 6 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_11 (b11_0 G b0_11))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 113250863692065 0 1 3 7 6 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186032221344865 0 8 9 2 3 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 662871242785 0 1 5 4 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 75866359433505 0 1 6 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 176511401658145 0 1 6 7 4 5 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186032221213825 0 8 9 2 3 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186033630478465 0 8 9 6 7 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 113250864280065 0 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
        · exact Or.inr (fast10 186259850020225 0 4 5 3 2 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e6 G with r0_8|b0_8
      · rcases e35 G with r3_11|b3_11
        · rcases e21 G with r2_5|b2_5
          · rcases e28 G with r3_4|b3_4
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 113838111609345 0 2 5 4 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 75905098002945 0 2 3 11 10 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                · exact Or.inr (fast10 186398731927585 0 1 5 4 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176211922216225 0 1 8 9 2 3 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 176211928483105 0 1 8 9 2 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 106215701182480 1 5 4 7 6 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
      · rcases e28 G with r3_4|b3_4
        · rcases e27 G with r2_11|b2_11
          · rcases e49 G with r6_9|b6_9
            · rcases e21 G with r2_5|b2_5
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 132310839271680 2 3 4 6 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 167608248910080 2 5 4 3 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                  · exact Or.inr (fast10 132604266545185 0 1 5 4 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 176211928483105 0 1 8 9 2 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186033630478465 0 8 9 6 7 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 123808173525025 0 1 5 4 7 6 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 176211922216225 0 1 8 9 2 3 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))

theorem b910_59 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (r5_10 : G.red 5 10) (b0_11 : G.blue 0 11) (b1_10 : G.blue 1 10) (b2_9 : G.blue 2 9) (b3_10 : G.blue 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e55 G with r7_11|b7_11
    · rcases e2 G with r0_4|b0_4
      · rcases e49 G with r6_9|b6_9
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 113457274355745 0 1 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 113251115938305 0 2 3 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
            · rcases e54 G with r7_10|b7_10
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 7986047681025 0 2 8 9 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                · rcases e41 G with r4_11|b4_11
                  · rcases e5 G with r0_7|b0_7
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 7973162791425 0 2 3 9 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 3807895683585 0 2 10 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 148453672169985 0 2 3 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 6599004686625 0 1 6 4 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 59375512488225 0 1 11 4 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 443548250625 0 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 148435234271745 0 2 3 7 6 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 186251311351585 0 1 6 5 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 185818911373345 0 1 5 4 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186324274677025 0 1 5 4 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186106670774305 0 1 8 9 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186324858455425 0 7 6 3 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 443549233665 0 2 3 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 148721843660065 0 1 8 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 186107492853025 0 1 8 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e23 G with r2_7|b2_7
          · rcases e52 G with r7_8|b7_8
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57176875206945 0 1 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e28 G with r3_4|b3_4
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 8131455824385 0 2 3 7 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 113611289199105 0 2 7 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 113251115938305 0 2 3 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e21 G with r2_5|b2_5
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 113272255230465 0 2 3 7 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 75867114538785 0 1 7 11 10 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_4 (r4_0 G r0_4))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 129783179784705 0 2 3 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 167650625869345 0 1 7 6 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 111052557879585 0 1 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 186367342765345 0 1 4 5 2 3 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 176541782013985 0 1 5 4 7 6 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 b9_11 (b11_0 G b0_11))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 94597736313345 0 2 3 7 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 186032221213825 0 8 9 2 3 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186243824518945 0 1 8 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186106922436385 0 1 8 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186251260102465 0 4 5 1 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e48 G with r6_8|b6_8
      · rcases e2 G with r0_4|b0_4
        · rcases e42 G with r5_6|b5_6
          · rcases e37 G with r4_7|b4_7
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57176489363745 0 1 11 10 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e4 G with r0_6|b0_6
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 75868607558145 0 2 3 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 92361278518785 0 4 5 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e50 G with r6_10|b6_10
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 9092604506625 0 2 3 9 8 4 5 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 111566225867265 0 2 4 5 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 129777890046465 0 2 3 7 6 10 11 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 589608333825 0 2 3 7 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 298282551585 0 1 6 9 8 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 95220549056545 0 1 6 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 589608333825 0 2 3 7 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 113911126066465 0 1 5 4 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 183908754810145 0 1 8 9 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e28 G with r3_4|b3_4
                            · rcases e43 G with r5_7|b5_7
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 94845921657345 0 2 8 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 654568600065 0 2 3 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 129776888328705 0 2 3 4 5 10 11 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_0 G r0_6))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 9922540941825 0 2 3 7 6 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 134429875935265 0 1 8 9 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 186230942762785 0 1 5 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 176405450348065 0 1 5 4 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 179729751622945 0 1 10 3 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 148724416275745 0 1 8 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 95220501018640 1 5 4 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 95220551153680 1 5 6 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 186251260102465 0 4 5 1 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 179665327113505 0 1 10 3 2 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 186251260233505 0 1 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_60 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 74012856191265 0 1 10 11 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 73669259135265 0 1 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e23 G with r2_7|b2_7
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 74038793763105 0 1 10 11 9 8 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
        · rcases e55 G with r7_11|b7_11
          · rcases e5 G with r0_7|b0_7
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 73668730751265 0 1 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e37 G with r4_7|b4_7
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 74039070031905 0 1 10 11 9 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 74013433331745 0 1 10 11 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 74039196844065 0 1 10 11 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 74013141764385 0 1 10 11 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 73669549623585 0 1 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 74039180132385 0 1 10 11 9 8 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 74039062202145 0 1 10 11 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 73668756076065 0 1 10 11 7 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 74038525335585 0 1 10 11 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 151068019728640 2 3 6 7 8 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
                                        · exact Or.inr (fast10 75910982371600 1 5 4 11 10 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_1 G b1_8))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 109368456513825 0 1 10 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 129743261567265 0 1 7 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 167560439529505 0 1 7 6 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 93011815589665 0 1 5 10 11 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 74038525335585 0 1 10 11 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 167423852019745 0 1 5 9 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 167488528187425 0 1 5 8 9 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 73669242423585 0 1 10 11 6 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 105840971852065 0 1 8 9 6 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 73668739107105 0 1 10 11 7 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 74038525331745 0 1 10 11 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 169751157932065 0 1 8 7 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169621147117345 0 1 5 9 8 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 150922561265920 2 3 8 9 6 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
            · rcases e20 G with r2_4|b2_4
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 73669007661345 0 1 10 11 3 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                · exact Or.inr (fast10 88543589589025 0 1 5 4 11 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 582659368225 0 1 5 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · rcases e1 G with r0_3|b0_3
            · rcases e26 G with r2_10|b2_10
              · rcases e20 G with r2_4|b2_4
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 74036764215585 0 1 10 11 9 8 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e10 G with r1_2|b1_2
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 150634258367265 0 1 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 74036646746145 0 1 10 11 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 151139904652065 0 1 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 74010883233825 0 1 10 11 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 151141241340705 0 1 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 74012890301985 0 1 10 11 9 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 130444755738880 2 3 8 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9))
                                · exact Or.inr (fast10 92949119107105 0 1 5 10 11 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                      · exact Or.inr (fast10 141100256408080 1 2 3 8 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                    · exact Or.inr (fast10 134429885857825 0 1 8 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 132230862741760 2 3 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
              · exact Or.inr (fast10 134429885866240 2 3 8 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_2 G b2_10))
            · exact Or.inr (fast10 88551072243745 0 1 5 4 11 7 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
      · rcases e35 G with r3_11|b3_11
        · rcases e26 G with r2_10|b2_10
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 3300272919585 0 1 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e28 G with r3_4|b3_4
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 74036646742305 0 1 10 11 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 131942268102945 0 1 7 6 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · exact Or.inr (fast10 151003343552545 0 1 7 6 9 8 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
              · exact Or.inr (fast10 289468417825 0 1 8 9 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 76529742841360 1 5 4 11 10 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 71032184722960 1 5 4 11 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))

theorem b910_61 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · exact Or.inl (fast9 158910653018625 0 2 3 7 6 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
  · rcases e26 G with r2_10|b2_10
    · exact Or.inl (fast9 151140771897600 2 3 7 6 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
    · rcases e33 G with r3_9|b3_9
      · rcases e37 G with r4_7|b4_7
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 151140973228545 0 2 3 7 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 53074790353185 0 1 11 9 8 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 507930577185 0 1 6 7 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e43 G with r5_7|b5_7
                · rcases e30 G with r3_6|b3_6
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 225224001825 0 1 9 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 92803825148160 2 3 6 10 11 9 8 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_7 (r7_2 G r2_7))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 508152744225 0 1 4 5 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 74039071023360 2 3 10 11 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 111568537002240 2 3 6 4 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 298627510785 0 2 3 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 123735379288320 2 3 6 4 5 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 654787817985 0 2 3 6 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 93086556553345 0 5 4 10 11 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 298627510785 0 2 3 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 186186834609985 0 5 4 1 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e25 G with r2_9|b2_9
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 516805965345 0 1 3 6 7 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 516812255745 0 2 3 6 7 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 106069670572545 0 2 3 7 6 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 93013801968400 1 3 2 10 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 53075468755200 2 3 11 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                                  · exact Or.inr (fast10 186325683669025 0 1 5 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 169759706482465 0 1 6 7 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 186188848824385 0 4 5 1 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e29 G with r3_5|b3_5
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 654567617025 0 2 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 151141059072000 3 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                              · exact Or.inr (fast10 185969483482945 0 9 8 1 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 298341446145 0 2 3 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 185819196441985 0 4 5 3 2 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 151140742533120 3 6 7 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                          · exact Or.inr (fast10 186042497926945 0 1 9 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e45 G with r5_9|b5_9
                      · rcases e52 G with r7_8|b7_8
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 508152744225 0 1 4 5 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 92773717389825 0 2 3 10 11 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 298909643265 0 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 346154284065 0 1 3 2 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 307498463745 0 2 3 9 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 185839045015585 0 1 4 5 8 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186251261216545 0 1 4 5 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 11429029841185 0 1 4 5 8 9 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11430925668385 0 1 4 5 8 9 7 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_0 G b0_10))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 208715334945 0 1 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 186042246264865 0 1 9 8 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185831516038945 0 1 8 7 6 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 298878185985 0 2 3 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 186113921677345 0 1 5 9 8 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e24 G with r2_8|b2_8
                        · rcases e45 G with r5_9|b5_9
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 130331672060160 2 3 7 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 507616004385 0 1 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 111532793475585 0 2 3 7 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 106035319222785 0 2 3 7 6 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 298372903425 0 2 3 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 516742670625 0 1 4 5 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                            · rcases e25 G with r2_9|b2_9
                                              · rcases e58 G with r9_10|b9_10
                                                · exact Or.inl (fast9 113838918017280 2 3 7 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                                · exact Or.inr (fast10 184054536405025 0 1 4 5 8 9 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                                              · exact Or.inr (fast10 436631471905 0 1 4 5 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 183908509745185 0 1 8 9 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 185818911242305 0 4 5 1 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 94560838780705 0 1 5 4 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 6887673202465 0 1 8 9 5 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 225224001825 0 1 9 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 186324858455425 0 7 6 3 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 57177445664545 0 1 11 10 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e24 G with r2_8|b2_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e28 G with r3_4|b3_4
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 130331940430080 2 3 4 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 516839131425 0 1 4 3 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 443549233665 0 2 3 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 123579899611425 0 1 7 4 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 149054239814145 0 2 3 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 654567617025 0 2 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 57558836977920 2 3 11 10 9 6 7 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_2 G r2_8))
                                            · exact Or.inr (fast10 186398732910625 0 1 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186115806134305 0 1 4 9 8 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 71023274177025 0 2 3 11 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 183620744730145 0 1 4 5 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186105234552865 0 1 8 9 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 185969808834625 0 9 8 1 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 183619889109025 0 1 4 5 7 6 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 185818594834465 0 1 6 7 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 130331655348480 2 3 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                      · exact Or.inr (fast10 186106930266145 0 1 8 9 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e34 G with r3_10|b3_10
                      · rcases e49 G with r6_9|b6_9
                        · rcases e45 G with r5_9|b5_9
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 345581521185 0 1 4 5 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 151131903037440 3 7 6 8 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_3 G r3_10))
                              · exact Or.inr (fast10 185848977098785 0 1 4 5 7 6 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186260976044065 0 1 6 7 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186261007501345 0 1 5 7 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 362757196065 0 1 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e48 G with r6_8|b6_8
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 507973743105 0 2 3 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 186186834609985 0 5 4 1 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 11026628319265 0 1 4 5 7 6 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 11438844516385 0 1 4 5 7 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11438658721825 0 1 5 7 6 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11511642065185 0 1 6 7 5 4 9 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_0 G b0_10))
        · rcases e49 G with r6_9|b6_9
          · rcases e22 G with r2_6|b2_6
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 443549233665 0 2 3 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
              · rcases e51 G with r6_11|b6_11
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 362790742305 0 1 4 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 53283431745825 0 1 11 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150929563595265 0 2 3 9 8 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 88404194238720 2 3 7 6 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e25 G with r2_9|b2_9
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 149053455540480 2 3 7 5 4 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 88614644424960 2 3 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 92801408731425 0 1 6 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 132375341441280 2 3 5 4 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                        · exact Or.inr (fast10 185818595817505 0 1 6 7 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 185818912356385 0 1 4 5 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e55 G with r7_11|b7_11
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 141245255328000 2 3 7 5 4 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_2 G r2_6))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 131959538131200 2 3 7 8 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 132376411779585 0 2 3 7 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 6887424132385 0 1 8 9 2 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 186325617805345 0 1 4 5 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186251259119425 0 5 4 1 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 169614707721505 0 1 8 9 2 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 88412782076160 2 3 7 6 11 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8))
                                · exact Or.inr (fast10 185832368899105 0 1 8 2 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186107246805025 0 1 8 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 186186834606145 0 5 4 1 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e29 G with r3_5|b3_5
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 506944895265 0 1 3 5 4 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 181421723825185 0 1 3 2 10 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 179222700577825 0 1 10 2 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
            · rcases e34 G with r3_10|b3_10
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 443549233665 0 2 3 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e57 G with r8_11|b8_11
                  · rcases e11 G with r1_3|b1_3
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 580978620705 0 1 3 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 150930040688640 3 7 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10))
                        · exact Or.inr (fast10 176211612927265 0 1 8 9 2 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 185819168453665 0 1 3 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 75881463219745 0 1 8 11 10 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 185818911377185 0 1 5 4 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186106931249185 0 1 8 9 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e2 G with r0_4|b0_4
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 106069670572545 0 2 3 7 6 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 111567144825345 0 2 3 7 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
            · exact Or.inr (fast10 183908503148065 0 1 8 9 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 186251260098625 0 4 5 1 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
end WildCycles.Offset
