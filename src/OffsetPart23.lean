import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_477 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (b0_11 : G.blue 0 11) (b2_5 : G.blue 2 5) (r1_8 : G.red 1 8) (b2_7 : G.blue 2 7) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e49 G with r6_9|b6_9
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 74255812665360 1 3 10 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_1 G r1_8))
      · rcases e52 G with r7_8|b7_8
        · rcases e30 G with r3_6|b3_6
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 4421259374625 0 1 3 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 75894085985040 1 3 2 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
              · rcases e17 G with r1_9|b1_9
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 3953354154000 1 3 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 74322094137360 1 3 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 92812213235745 0 1 3 10 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 131980155236385 0 1 3 5 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 8835626790945 0 1 7 6 4 5 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 244886894625 0 1 9 6 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 186252069962785 0 1 7 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 40101967905 0 1 4 5 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 167148366493200 1 4 6 7 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 6843040561185 0 1 9 7 6 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 59374794414625 0 1 11 7 6 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 131968574656545 0 1 4 6 7 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 57657795127585 0 1 11 10 4 5 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e42 G with r5_6|b5_6
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast9 31763699745 0 1 4 5 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 57657795127585 0 1 11 10 4 5 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 53139071867425 0 1 11 8 9 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 185818597057825 0 1 6 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 53293570365985 0 1 11 4 5 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e15 G with r1_7|b1_7
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 8835620501025 0 1 7 6 4 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 9179217557025 0 1 7 6 9 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 57215524296225 0 1 11 10 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 57692517322785 0 1 11 10 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 92804196009985 0 5 4 10 11 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                                        · rcases e1 G with r0_3|b0_3
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 8827856719905 0 1 4 5 6 7 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 9239884173345 0 1 4 6 7 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 53366953871905 0 1 11 4 5 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 57690007382305 0 1 11 10 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 148724421886465 0 2 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 186252069962785 0 1 7 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185818597057825 0 1 6 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 113902619992080 1 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 93013791486480 1 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 95220507542305 0 1 2 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 95220306215425 0 2 7 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e44 G with r5_8|b5_8
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 73699047317520 1 3 10 11 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                    · exact Or.inr (fast10 129951085169185 0 1 9 5 4 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148659829606945 0 1 9 8 5 4 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
          · rcases e24 G with r2_8|b2_8
            · rcases e18 G with r1_10|b1_10
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 23212864545 0 1 3 2 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 3944793261345 0 1 10 3 2 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 113938311688705 0 2 3 6 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 179222950999585 0 1 10 4 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 95220557881600 2 3 6 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
        · rcases e1 G with r0_3|b0_3
          · rcases e22 G with r2_6|b2_6
            · rcases e17 G with r1_9|b1_9
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 75892189796385 0 1 4 11 10 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 5523449813025 0 1 4 5 10 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57608513820705 0 1 11 10 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 57692423260705 0 1 11 10 4 5 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 186042153436705 0 1 9 8 7 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186252388729345 0 2 6 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186252338406145 0 3 2 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e31 G with r3_7|b3_7
      · rcases e6 G with r0_8|b0_8
        · rcases e17 G with r1_9|b1_9
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 92397772419105 0 1 3 10 11 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
            · rcases e44 G with r5_8|b5_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 167156711235600 1 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                · exact Or.inr (fast10 57658197740065 0 1 11 10 4 5 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 186187712561665 0 2 7 6 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186025040676385 0 1 9 6 7 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 111714116043265 0 2 5 4 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 186230947459585 0 2 3 7 6 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e7 G with r0_9|b0_9
    · rcases e30 G with r3_6|b3_6
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 8349504725025 0 1 4 5 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · exact Or.inr (fast10 185818915812385 0 1 3 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 185818882258465 0 1 3 6 7 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 113938244580385 0 1 3 2 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))

theorem b910_478 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (b0_11 : G.blue 0 11) (b2_5 : G.blue 2 5) (b1_8 : G.blue 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e22 G with r2_6|b2_6
    · rcases e40 G with r4_10|b4_10
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 8349483754785 0 1 4 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e37 G with r4_7|b4_7
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 8350288995600 1 4 7 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 113285019214080 2 3 7 4 5 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6))
              · rcases e30 G with r3_6|b3_6
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 8835905582625 0 1 4 7 6 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 9239632515105 0 1 4 7 6 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 6894387667200 2 3 7 9 8 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_2 G r2_6))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 95138777145600 2 3 7 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                            · exact Or.inr (fast10 105842230143265 0 1 8 9 7 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 167569038516480 2 3 7 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                          · exact Or.inr (fast10 141027236161825 0 1 8 9 5 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 5523449813025 0 1 4 5 10 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 132230862080545 0 1 8 9 6 7 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_0 G b0_2))
                      · exact Or.inr (fast10 123434768050465 0 1 8 9 6 7 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 176212178662945 0 1 8 9 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
          · rcases e33 G with r3_9|b3_9
            · rcases e26 G with r2_10|b2_10
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 150856522932480 2 3 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 4913593804065 0 1 4 10 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e35 G with r3_11|b3_11
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 131980117370145 0 1 4 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 4842978496545 0 1 4 10 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 10446521398800 1 4 5 7 6 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_1 G r1_10))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 150650360067600 1 4 5 8 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 7722445059105 0 1 3 2 6 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 76308818764560 1 3 2 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_1 G r1_4))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 150856515352080 1 4 9 8 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                                        · exact Or.inr (fast10 141027841476385 0 1 8 9 4 5 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 436383265345 0 2 3 1 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 111341028769825 0 1 8 9 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 141027840128545 0 1 8 9 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 186260691091585 0 6 7 4 5 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 150922740501025 0 1 8 9 5 4 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
            · exact Or.inr (fast10 176212047058465 0 1 8 9 3 2 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_7 b7_11 (b11_0 G b0_11))
      · rcases e53 G with r7_9|b7_9
        · rcases e4 G with r0_6|b0_6
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 94558155405345 0 1 4 5 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 6006662971425 0 1 4 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 186105233700385 0 1 8 9 5 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 148724421885985 0 1 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 113538812611105 0 1 8 9 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
    · rcases e46 G with r5_10|b5_10
      · rcases e39 G with r4_9|b4_9
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 10193937334305 0 1 4 9 8 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_0 G r0_10))
          · exact Or.inr (fast10 169614823654945 0 1 8 9 5 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 176212180010785 0 1 8 9 4 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 130032438610465 0 1 8 9 5 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
  · rcases e8 G with r0_10|b0_10
    · rcases e20 G with r2_4|b2_4
      · rcases e30 G with r3_6|b3_6
        · rcases e39 G with r4_9|b4_9
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 6629684892705 0 1 4 2 3 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
            · rcases e51 G with r6_11|b6_11
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 150839369164065 0 1 9 4 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e46 G with r5_10|b5_10
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 151002577830945 0 1 4 2 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 9896485934625 0 1 7 6 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 80266043557665 0 1 4 11 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 6150515023905 0 1 4 5 10 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 10411085021985 0 1 2 3 6 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 10412699615265 0 1 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 150633201226785 0 1 4 2 3 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 10411089027105 0 1 4 5 6 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e50 G with r6_10|b6_10
                                            · rcases e58 G with r9_10|b9_10
                                              · exact Or.inl (fast9 10475526116385 0 1 4 2 3 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 111341128947745 0 1 8 9 10 11 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_0 G b0_7))
                                            · exact Or.inr (fast10 149122716812065 0 1 2 3 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 186107380659745 0 1 8 9 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 150658980467745 0 1 4 2 3 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 176358209635105 0 1 2 3 8 9 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 186230595142945 0 1 7 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 123435218278945 0 1 8 9 5 4 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130032287652385 0 1 8 9 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 176211927004705 0 1 8 9 5 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 176212045825825 0 1 8 9 4 5 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 176212178662945 0 1 8 9 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 176212044842785 0 1 8 9 5 4 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 169614706243105 0 1 8 9 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_479 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (r1_9 : G.red 1 9) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 94590619287585 0 1 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
  · rcases e49 G with r6_9|b6_9
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 132186282197025 0 1 9 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
      · rcases e37 G with r4_7|b4_7
        · rcases e20 G with r2_4|b2_4
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167569306877985 0 1 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 113903410479120 1 4 7 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · exact Or.inr (fast10 93022138151425 0 2 3 10 11 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 57836575348225 0 7 11 10 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 93022021169665 0 2 3 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e2 G with r0_4|b0_4
      · rcases e13 G with r1_5|b1_5
        · rcases e41 G with r4_11|b4_11
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 148461000917025 0 1 5 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 148667156201505 0 1 9 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e20 G with r2_4|b2_4
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 225033418785 0 1 9 8 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 148659103137825 0 1 9 8 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 57198059784225 0 1 11 10 8 6 7 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_0 G r0_4))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 57196180764705 0 1 11 10 8 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 57608396961825 0 1 11 10 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 167155835626785 0 1 5 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 167559628521585 0 5 4 6 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 167155933197345 0 1 3 2 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 167151624521505 0 1 5 4 6 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 111671173461025 0 1 3 2 10 11 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 436067709985 0 1 3 2 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 74184023644705 0 1 10 11 7 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 94588069189665 0 1 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 75892075890465 0 1 5 11 10 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                                      · exact Or.inr (fast10 186232052396545 0 2 3 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 113902538203920 1 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 186253411628065 0 1 3 2 8 9 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186106843793185 0 1 8 9 5 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 75892075886625 0 1 5 11 10 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · exact Or.inr (fast10 57691349228065 0 1 11 10 7 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e9 G with r0_11|b0_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 167157530099745 0 1 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 148659103137825 0 1 9 8 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 158331126101025 0 1 3 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 158699159565345 0 1 3 2 9 8 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 158351258760225 0 1 3 2 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 111274140106785 0 1 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 129764728307745 0 1 7 6 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 76519953164065 0 1 7 11 10 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 53220108470305 0 1 11 7 6 9 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) (b5_0 G b0_5))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 111274154852385 0 1 9 8 10 11 5 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 591218947105 0 1 3 2 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                        · exact Or.inr (fast10 74248804245760 2 3 10 11 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 3851133797665 0 1 10 3 2 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 186092935874305 0 7 6 9 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 92911575642625 0 2 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 132217970924065 0 1 5 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 92910470705665 0 2 3 10 11 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))

theorem b910_480 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (r1_9 : G.red 1 9) (b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (r1_6 : G.red 1 6) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · exact Or.inl (fast9 113284211688720 1 4 5 3 2 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_1 G r1_6))
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 129763914258465 0 1 4 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 94590366516240 1 4 5 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 94590363382800 1 4 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
        · rcases e18 G with r1_10|b1_10
          · rcases e49 G with r6_9|b6_9
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 113903371568400 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · rcases e6 G with r0_8|b0_8
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 131980117366305 0 1 4 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 132254978299425 0 1 6 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 73708199085345 0 1 10 11 2 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 75894085985040 1 3 2 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 148678956613665 0 1 9 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                              · exact Or.inr (fast10 92865791867425 0 1 3 10 11 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113251115940385 0 1 3 6 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                        · exact Or.inr (fast10 130030143887905 0 1 8 9 3 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · rcases e4 G with r0_6|b0_6
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 94590363436065 0 1 4 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 94590363251745 0 1 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 74322093933840 1 4 10 11 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 123808430175265 0 1 3 2 6 7 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 130403805770785 0 1 3 2 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 76528574555905 0 6 7 11 10 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e8 G with r0_10|b0_10
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 150660272293665 0 1 4 6 7 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 111714114945280 2 5 4 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (fast10 169739377979905 0 2 3 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 113902583170320 1 4 6 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · exact Or.inr (fast10 73668731894305 0 1 10 11 7 6 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_481 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (r1_9 : G.red 1 9) (_b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (r1_6 : G.red 1 6) (_b2_11 : G.blue 2 11) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · exact Or.inl (fast9 113284211692560 1 4 5 2 3 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_1 G r1_6))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 94590366531600 1 4 5 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 94590363386640 1 4 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
      · rcases e4 G with r0_6|b0_6
        · rcases e49 G with r6_9|b6_9
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 94590363255585 0 1 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 148461249073185 0 1 4 6 7 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
              · rcases e42 G with r5_6|b5_6
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 94590363451425 0 1 4 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 111274163730465 0 1 9 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 73699642332705 0 1 10 11 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 76528575013120 2 6 7 11 10 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                      · exact Or.inr (fast10 73668731905825 0 1 10 11 7 6 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                · exact Or.inr (fast10 150635078263585 0 1 2 4 5 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
          · rcases e18 G with r1_10|b1_10
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 73699642332705 0 1 10 11 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 111714115928320 2 4 5 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 74149766666785 0 1 10 11 7 6 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 75894085988880 1 2 3 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
          · exact Or.inr (fast10 148436658971425 0 1 2 4 5 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_482 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (r1_9 : G.red 1 9) (b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (r1_6 : G.red 1 6) (b2_11 : G.blue 2 11) (b3_11 : G.blue 3 11) (r4_7 : G.red 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 167144347533345 0 1 6 8 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 167569306877985 0 1 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 167569021599825 0 4 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · exact Or.inr (fast10 92910470705665 0 2 3 10 11 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
  · rcases e42 G with r5_6|b5_6
    · rcases e1 G with r0_3|b0_3
      · rcases e26 G with r2_10|b2_10
        · exact Or.inl (fast9 7722439514145 0 1 4 5 6 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 18580150305 0 1 6 8 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 506894456865 0 1 4 5 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 223428974625 0 1 9 8 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 224822464545 0 1 9 8 7 4 5 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_0 G r0_3))
                · rcases e16 G with r1_8|b1_8
                  · rcases e2 G with r0_4|b0_4
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 31763699745 0 1 4 5 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e13 G with r1_5|b1_5
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 27737167905 0 1 4 5 6 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 148461252575265 0 1 5 6 7 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · exact Or.inr (fast10 111712695435520 2 7 6 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 176220766500385 0 1 5 9 8 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 76529995505920 2 4 5 11 10 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 31763699745 0 1 4 5 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 176220766631425 0 4 5 9 8 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 176212178662945 0 1 8 9 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · rcases e40 G with r4_10|b4_10
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 149079727407120 1 4 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 5722919534625 0 1 9 8 10 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
            · rcases e22 G with r2_6|b2_6
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 654786831120 1 3 2 6 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e24 G with r2_8|b2_8
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 654818034960 1 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10119051478305 0 1 9 8 2 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_0 G r0_10))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 654784488720 1 4 5 6 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e20 G with r2_4|b2_4
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57206968223265 0 1 11 10 4 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 444680328225 0 1 4 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 6820567909665 0 1 9 8 2 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 223498167585 0 1 9 8 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 94781489743905 0 1 9 8 11 10 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) r2_6 (r6_0 G r0_6))
                                        · exact Or.inr (fast10 151075480156705 0 1 3 4 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 111566081569825 0 1 3 2 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 94781498130465 0 1 9 8 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 169840193385505 0 1 3 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e28 G with r3_4|b3_4
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 167157526836240 1 4 3 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 130395241005840 1 6 2 3 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 654751061520 1 6 5 4 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 53139925399585 0 1 11 8 9 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 57803941412880 1 8 11 10 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                                    · exact Or.inr (fast10 169600513112065 0 6 7 9 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 141182459195425 0 1 3 4 5 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 141027840124705 0 1 8 9 5 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 141246882721825 0 1 3 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e4 G with r0_6|b0_6
                      · rcases e15 G with r1_7|b1_7
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 435016661025 0 1 4 7 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 111068819423265 0 1 7 8 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 92947395000865 0 1 3 10 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 76519953164065 0 1 7 11 10 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                      · exact Or.inr (fast10 141173871096865 0 1 3 2 8 9 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 92938807424545 0 1 3 10 11 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 5723454308385 0 1 9 8 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e57 G with r8_11|b8_11
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 130396333604880 1 5 6 7 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 94835716421665 0 1 5 9 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 94784175765505 0 5 9 8 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e24 G with r2_8|b2_8
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 653712844560 1 4 7 6 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e4 G with r0_6|b0_6
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 225368892705 0 1 9 8 2 3 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                · rcases e16 G with r1_8|b1_8
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57197849935905 0 1 11 10 8 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_6 (r6_0 G r0_6))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 76375407132705 0 1 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 509104833825 0 1 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 509109011745 0 1 4 5 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 6087952760865 0 1 4 5 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 132392455176225 0 1 4 5 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 370592151585 0 1 4 7 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                                          · exact Or.inr (fast10 57177161443105 0 1 11 10 4 5 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 57690007378465 0 1 11 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 53191145462305 0 1 11 4 5 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 59375897385505 0 1 11 5 4 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 60035061732385 0 1 11 2 3 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 57657795123745 0 1 11 10 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 183906210318625 0 1 8 9 5 4 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
              · rcases e16 G with r1_8|b1_8
                · rcases e53 G with r7_9|b7_9
                  · rcases e10 G with r1_2|b1_2
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 298123211280 1 2 3 9 8 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_6 (r6_1 G r1_6))
                      · exact Or.inr (fast10 148711536996865 0 2 3 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 148436659094305 0 1 2 3 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 76418649567745 0 2 3 11 10 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 141027840124705 0 1 8 9 5 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · rcases e11 G with r1_3|b1_3
            · rcases e5 G with r0_7|b0_7
              · rcases e49 G with r6_9|b6_9
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 76375658790945 0 1 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3661836582945 0 1 10 8 9 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 179727210464545 0 1 10 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 109515094892800 2 3 10 4 5 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (fast10 167489235788545 0 3 2 8 9 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
            · exact Or.inr (fast10 186251264668705 0 1 3 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e6 G with r0_8|b0_8
      · rcases e32 G with r3_8|b3_8
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 39785432865 0 1 6 7 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_0 G r0_8))
          · rcases e26 G with r2_10|b2_10
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 8834803590945 0 1 6 4 5 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 94596705322785 0 1 6 4 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                · rcases e49 G with r6_9|b6_9
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 6635780343585 0 1 6 4 5 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 167148366489360 1 4 6 7 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 6636848908065 0 1 6 7 4 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 61573815573025 0 1 11 7 6 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e5 G with r0_7|b0_7
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 5534338217505 0 1 4 5 10 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 6629684888865 0 1 4 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57207219578145 0 1 11 10 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 53190040525345 0 1 11 7 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 167126645504545 0 1 7 6 5 4 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 92911575642625 0 2 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 132229163817505 0 1 8 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e16 G with r1_8|b1_8
              · rcases e7 G with r0_9|b0_9
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 653965750305 0 1 6 7 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 149079724326945 0 1 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 653959460385 0 1 6 7 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 8350547116065 0 1 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 113903657091105 0 1 6 7 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 8350828003425 0 5 4 6 7 1 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 113903690514465 0 1 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 653422523985 0 7 6 4 1 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 640091112225 0 1 2 3 8 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 92911575642625 0 2 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 92804202115585 0 2 3 10 11 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 113903690514465 0 1 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e31 G with r3_7|b3_7
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 641565161505 0 1 4 5 8 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 654244538145 0 1 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 3936460603425 0 1 10 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                · exact Or.inr (fast10 111671425123105 0 1 2 3 10 11 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 185819450344225 0 1 2 4 5 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · rcases e49 G with r6_9|b6_9
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 113903690514465 0 1 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 3953064701985 0 1 10 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                                              · exact Or.inr (fast10 176576145670945 0 1 2 3 7 6 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 181421976470305 0 1 2 3 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 176431221981985 0 1 2 3 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 182072260379425 0 1 2 3 10 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 179222953215265 0 1 10 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 132354589891105 0 1 7 6 5 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e10 G with r1_2|b1_2
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 40925283105 0 1 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 23464526625 0 1 2 3 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 40358069025 0 1 2 3 6 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_0 G r0_8))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 637925732880 1 2 3 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 167144642261520 1 2 3 8 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 186231199117825 0 2 3 6 7 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 57864356914465 0 1 11 10 2 3 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 93086562660865 0 2 3 10 11 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 93047908545025 0 2 3 10 11 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 111739891893025 0 1 2 3 10 11 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 141027236157985 0 1 8 9 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e10 G with r1_2|b1_2
          · rcases e39 G with r4_9|b4_9
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 40925283105 0 1 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
              · rcases e19 G with r1_11|b1_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 57215529910305 0 1 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 590394753825 0 1 2 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 590390575905 0 1 2 3 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 57610695278625 0 1 11 10 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 148797436998145 0 2 3 8 9 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 186179978801665 0 2 3 8 9 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 53293118167585 0 1 11 7 6 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 176285195579905 0 2 3 8 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 176358209635105 0 1 2 3 8 9 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 93022138151425 0 2 3 10 11 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_483 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (_r1_9 : G.red 1 9) (b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (r1_6 : G.red 1 6) (b2_11 : G.blue 2 11) (b3_11 : G.blue 3 11) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e50 G with r6_10|b6_10
    · rcases e29 G with r3_5|b3_5
      · rcases e26 G with r2_10|b2_10
        · exact Or.inl (fast9 7735374730785 0 1 4 5 3 2 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 588466382625 0 1 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 40924042785 0 1 4 5 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
            · rcases e32 G with r3_8|b3_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57213351002145 0 1 11 10 6 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                · rcases e7 G with r0_9|b0_9
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 7724905746465 0 1 4 5 3 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 57658334336545 0 1 11 10 3 2 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 53465742591265 0 1 11 3 2 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 186260691124480 2 6 7 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e16 G with r1_8|b1_8
        · rcases e21 G with r2_5|b2_5
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 588466386465 0 1 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 14050301985 0 1 8 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 40672388385 0 1 4 5 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                · rcases e18 G with r1_10|b1_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 3337263351585 0 1 10 6 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_0 G r0_8))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 6637993788705 0 1 4 5 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 167157529969680 1 4 5 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 186260691124480 2 6 7 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 53293034609185 0 1 11 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74218384824865 0 1 10 11 7 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e7 G with r0_9|b0_9
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 149079724326945 0 1 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
              · rcases e18 G with r1_10|b1_10
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 76521117253665 0 1 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 6152377270305 0 1 4 5 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 8350863654945 0 1 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 6150460503585 0 1 4 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167157530099745 0 1 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 654814958625 0 1 4 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 645654607905 0 1 4 6 7 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 652922349345 0 1 5 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 113902619983905 0 1 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 144699180785920 2 3 10 5 4 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 3951437379105 0 1 10 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 57827531292705 0 1 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 176576112505345 0 2 3 6 7 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 149096625414400 2 3 6 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                                  · exact Or.inr (fast10 53053454981665 0 1 11 9 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 74320198006305 0 1 10 11 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 131942841621025 0 1 5 4 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 654244541985 0 1 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e24 G with r2_8|b2_8
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 111080806520865 0 1 4 6 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 74103662321920 2 3 10 11 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                                      · exact Or.inr (fast10 149096339104000 2 6 7 4 5 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                                  · exact Or.inr (fast10 167127213713185 0 1 5 4 7 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                · exact Or.inr (fast10 123581395896865 0 1 5 4 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e22 G with r2_6|b2_6
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 57197817495585 0 1 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 654814954785 0 1 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150642561974385 0 8 7 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169687722177025 0 2 3 8 9 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 106069857966625 0 1 5 4 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 130032724353280 2 3 8 9 5 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_2 G b2_6))
                        · exact Or.inr (fast10 53293034609185 0 1 11 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e30 G with r3_6|b3_6
                  · rcases e24 G with r2_8|b2_8
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 75905057912865 0 1 4 11 10 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 652923332385 0 1 4 5 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 73669015869985 0 1 10 11 4 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 74257039493665 0 1 10 11 7 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                  · exact Or.inr (fast10 73669268757025 0 1 10 11 3 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
            · rcases e19 G with r1_11|b1_11
              · rcases e44 G with r5_8|b5_8
                · rcases e49 G with r6_9|b6_9
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 57215498453025 0 1 11 10 6 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 57197817495585 0 1 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 6637989610785 0 1 4 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 8836157237025 0 1 4 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 7718161324065 0 1 4 5 8 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 6618700023585 0 1 4 5 8 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 57556966244385 0 1 11 10 9 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 151321704804865 0 2 3 6 7 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 23777732385 0 1 4 5 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 167143070380560 1 2 3 8 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 111739758199585 0 1 2 3 10 11 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 95284925531905 0 5 4 7 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 57556966244385 0 1 11 10 9 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 76281210745345 0 2 3 11 10 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 93048476742145 0 2 3 10 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 93086445679105 0 2 3 10 11 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e30 G with r3_6|b3_6
                · rcases e24 G with r2_8|b2_8
                  · rcases e51 G with r6_11|b6_11
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 5536317929505 0 1 4 5 10 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 40101967905 0 1 4 5 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e49 G with r6_9|b6_9
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158351287875105 0 1 4 5 8 2 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_6 r6_11 (r11_0 G r0_11))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 23207319585 0 1 4 5 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 75905057912865 0 1 4 11 10 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_0 G r0_8))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 131980150916385 0 1 4 3 2 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 23777736225 0 1 4 5 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e32 G with r3_8|b3_8
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 148455699973665 0 1 4 5 8 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 57863688447265 0 1 11 10 2 3 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                                              · exact Or.inr (fast10 53503488001825 0 1 11 7 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 148868016832545 0 1 4 5 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 151321098614305 0 1 7 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 59376219477025 0 1 11 2 3 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 53465742591265 0 1 11 3 2 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 53466058150945 0 1 11 2 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 93086445679105 0 2 3 10 11 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 93048161186305 0 2 3 10 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 53503487997985 0 1 11 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 53465742595105 0 1 11 2 3 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 141027135887905 0 1 8 9 5 4 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e19 G with r1_11|b1_11
      · rcases e7 G with r0_9|b0_9
        · rcases e24 G with r2_8|b2_8
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 652890892065 0 1 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e13 G with r1_5|b1_5
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 654244538145 0 1 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 645654611745 0 1 4 6 7 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 113902570635345 0 6 4 5 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 9446330990625 0 1 5 4 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                        · exact Or.inr (fast10 111328143880705 0 2 3 9 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 167415258307105 0 1 8 9 3 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 148435516037665 0 1 5 4 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57837732962560 2 3 11 10 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
        · exact Or.inr (fast10 76555486769665 0 2 3 11 10 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 61574383770145 0 1 11 5 4 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 93022021169665 0 2 3 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_484 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (r1_9 : G.red 1 9) (b5_11 : G.blue 5 11) (r7_8 : G.red 7 8) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e32 G with r3_8|b3_8
    · rcases e37 G with r4_7|b4_7
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167350800678945 0 1 9 8 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e53 G with r7_9|b7_9
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 167414973538560 2 3 8 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 646513316880 1 4 5 2 3 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_1 G r1_9))
              · rcases e6 G with r0_8|b0_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 132393776381985 0 1 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e35 G with r3_11|b3_11
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 590390575905 0 1 2 3 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 590390445345 0 1 4 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 131981124003105 0 1 4 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 452985046305 0 1 4 3 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150660272320545 0 1 4 6 7 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 148461186158625 0 1 4 5 7 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 245892548385 0 1 9 7 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 169875678299425 0 1 6 7 2 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 186230911305505 0 1 6 7 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 130292188337185 0 1 6 2 3 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 92949367160865 0 1 4 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57764995203105 0 1 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 452985046305 0 1 4 3 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 40674607905 0 1 2 3 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 233095852065 0 1 9 7 6 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 95177609869345 0 1 6 7 11 10 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_0 G b0_5))
                              · exact Or.inr (fast10 132354841549345 0 1 6 7 5 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 94559134185505 0 1 6 7 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 88374379059745 0 1 6 7 11 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · rcases e20 G with r2_4|b2_4
                  · rcases e31 G with r3_7|b3_7
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 113903656914960 1 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 88623487674145 0 1 6 7 11 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 123807859758625 0 1 6 7 3 2 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 88623488108065 0 1 6 7 11 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_2 G b2_11) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 132286123121185 0 1 6 7 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 131942526065185 0 1 6 7 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 88477456701985 0 1 6 7 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 96758154107425 0 1 6 7 11 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_485 (b0_2 : G.blue 0 2) (_r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (r1_9 : G.red 1 9) (b5_11 : G.blue 5 11) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e15 G with r1_7|b1_7
    · rcases e4 G with r0_6|b0_6
      · rcases e13 G with r1_5|b1_5
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167157278310465 0 4 5 1 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e28 G with r3_4|b3_4
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 113284208608545 0 1 4 3 2 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 113284211822625 0 1 5 4 3 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 7731095557665 0 1 5 4 3 2 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 515550500385 0 1 5 4 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e30 G with r3_6|b3_6
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 5523482380065 0 1 5 4 10 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 111274164191265 0 1 9 8 10 11 4 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) r3_6 (r6_0 G r0_6))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 9238629077025 0 1 5 4 3 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 5721047857185 0 1 9 8 10 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 74185265455360 2 3 10 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                                  · exact Or.inr (fast10 186252380899105 0 1 6 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 179728619741440 2 3 10 6 7 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_2 G b2_11))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 4834138980465 0 5 4 10 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 186042248361985 0 5 9 8 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 148803591209025 0 4 5 1 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                        · exact Or.inr (fast10 179665080951040 2 3 10 4 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 148803591209025 0 4 5 1 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · exact Or.inr (fast10 176366546072065 0 2 3 4 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 132239361874465 0 1 5 9 8 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 92876962804225 0 2 3 10 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 132302984223265 0 1 7 8 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 92940418036225 0 2 3 10 11 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))

theorem b910_486 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (b3_10 : G.blue 3 10) (b1_9 : G.blue 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e41 G with r4_11|b4_11
    · rcases e4 G with r0_6|b0_6
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 113903376072705 0 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e20 G with r2_4|b2_4
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 113284208612385 0 1 4 2 3 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 92374167846945 0 1 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e49 G with r6_9|b6_9
                · rcases e14 G with r1_6|b1_6
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 111067905103905 0 1 6 8 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e42 G with r5_6|b5_6
                        · rcases e33 G with r3_9|b3_9
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167568149271585 0 1 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10412447957025 0 1 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 3659463681825 0 1 10 8 9 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 57608547498000 1 4 11 10 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_1 G r1_6))
                                  · exact Or.inr (fast10 113976956429185 0 3 2 6 7 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 113284208735265 0 1 3 2 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167568237330465 0 1 4 5 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 76375658790945 0 1 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 57610670833920 2 4 11 10 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                                    · exact Or.inr (fast10 167416219858465 0 1 8 9 5 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148721838234145 0 1 8 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 141027236157985 0 1 8 9 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 141027135887905 0 1 8 9 5 4 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 93086554272385 0 2 3 10 11 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132230852680225 0 1 8 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 113285018222625 0 1 7 5 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
            · exact Or.inr (fast10 76554312378145 0 1 7 11 10 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
      · rcases e24 G with r2_8|b2_8
        · rcases e28 G with r3_4|b3_4
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 75894346686720 2 3 4 11 10 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
            · exact Or.inr (fast10 148642816091425 0 1 9 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 148642816417825 0 1 9 5 4 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 148659991766305 0 1 9 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e30 G with r3_6|b3_6
      · rcases e16 G with r1_8|b1_8
        · rcases e44 G with r5_8|b5_8
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167157279424545 0 1 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e24 G with r2_8|b2_8
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 31512041505 0 1 4 5 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                · rcases e22 G with r2_6|b2_6
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 24029394465 0 1 4 5 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 9931411621665 0 1 4 5 7 6 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 r8_10 (r10_0 G r0_10))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 589605004560 1 4 5 7 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (fast10 113458545002785 0 1 9 5 4 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 92911575642625 0 2 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 105761292527905 0 1 9 5 4 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · rcases e4 G with r0_6|b0_6
                · rcases e50 G with r6_10|b6_10
                  · rcases e37 G with r4_7|b4_7
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 131980922607120 1 4 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 129764002332705 0 1 4 5 8 10 11 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_0 G r0_6))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 433947117345 0 1 4 5 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 6618700023585 0 1 4 5 8 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 132375342415905 0 1 4 5 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 516563361825 0 1 4 7 6 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 57202882117665 0 1 11 10 6 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 36097443105 0 1 4 3 2 7 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 290271485985 0 1 8 9 6 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 3318270554145 0 1 10 8 5 4 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 179727210464545 0 1 10 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 57763022920225 0 1 11 10 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 113285224661025 0 1 4 7 6 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 148660243424545 0 1 9 8 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 105762118915105 0 1 9 2 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 148657419150625 0 1 9 8 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 132149168937505 0 1 9 5 4 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 183844330300705 0 1 9 8 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 148659991766305 0 1 9 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 132164739308065 0 1 9 8 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 132229163817505 0 1 8 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 105761292524065 0 1 9 5 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
  · rcases e51 G with r6_11|b6_11
    · rcases e39 G with r4_9|b4_9
      · rcases e42 G with r5_6|b5_6
        · rcases e16 G with r1_8|b1_8
          · rcases e37 G with r4_7|b4_7
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113902620966945 0 1 4 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e1 G with r0_3|b0_3
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 7722439514145 0 1 4 5 6 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 129763914258465 0 1 4 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 92371970199585 0 1 8 10 11 6 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e44 G with r5_8|b5_8
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 506894456865 0 1 4 5 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150929569677345 0 1 4 9 8 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 169533104346145 0 1 9 2 3 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 167349111388705 0 1 9 8 5 4 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · exact Or.inr (fast10 140946235025185 0 1 9 5 4 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · rcases e22 G with r2_6|b2_6
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 131980120450320 1 4 5 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150920979873825 0 1 8 9 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167155920471585 0 1 4 5 6 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e20 G with r2_4|b2_4
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 129766397248545 0 1 4 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 296496625185 0 1 4 9 8 2 3 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_5 G r5_6) (r5_0 G r0_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 131980156216080 1 3 2 4 5 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 131980154000400 1 4 5 2 3 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e40 G with r4_10|b4_10
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 167155902604560 1 4 5 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                              · rcases e52 G with r7_8|b7_8
                                                · rcases e59 G with r9_11|b9_11
                                                  · exact Or.inl (fast9 132392421761280 2 3 6 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 148459990766625 0 1 4 2 3 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 148642816091425 0 1 9 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 169769325048865 0 1 3 2 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 76375575240960 2 3 6 11 10 8 9 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_7 (r7_2 G r2_7))
                                              · exact Or.inr (fast10 113938244580385 0 1 3 2 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 169550283822625 0 1 9 8 3 2 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 93086444695585 0 1 3 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 23780078625 0 1 3 2 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 129764002301985 0 1 4 5 8 10 11 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_0 G r0_6))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 148455699973665 0 1 4 5 8 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                            · rcases e5 G with r0_7|b0_7
                                              · exact Or.inl (fast9 36863964705 0 1 4 5 6 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 167334614758945 0 1 9 5 4 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 169685574694945 0 1 3 8 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 186040809064225 0 1 9 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 11219803543585 0 1 9 8 7 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 140946235029025 0 1 9 5 4 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 150641807016720 1 8 2 3 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 130038868680960 2 3 4 9 8 10 11 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_2 G r2_5))
                                  · exact Or.inr (fast10 169533218252065 0 1 9 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169533218578465 0 1 9 5 4 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e4 G with r0_6|b0_6
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 92372013053985 0 1 8 10 11 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 148804393500705 0 1 7 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                · exact Or.inr (fast10 106279775598625 0 1 7 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 148659991766305 0 1 9 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 169477269771265 0 9 8 2 3 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167422228365345 0 1 4 9 8 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 186025070593825 0 1 9 5 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 111258850339105 0 1 9 5 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 132149168937505 0 1 9 5 4 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 132230774037025 0 1 8 9 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 132149252495905 0 1 9 5 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 132149169920545 0 1 9 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 132149000837665 0 1 9 5 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_487 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b6_8 : G.blue 6 8) (r3_5 : G.red 3 5) (r1_10 : G.red 1 10) (r3_10 : G.red 3 10) (b7_9 : G.blue 7 9) (r2_10 : G.red 2 10) (b0_9 : G.blue 0 9) (_b0_7 : G.blue 0 7) (r3_11 : G.red 3 11) (r7_8 : G.red 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · exact Or.inl (fast9 10330520586000 1 4 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_1 G r1_10))
  · rcases e28 G with r3_4|b3_4
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 6629433230625 0 1 4 3 2 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
      · rcases e17 G with r1_9|b1_9
        · exact Or.inl (fast9 10047086557200 1 9 8 7 6 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_1 G r1_10))
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 3339454927905 0 1 10 2 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
          · rcases e11 G with r1_3|b1_3
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 151141308637200 1 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 4421259371280 1 3 2 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                · rcases e40 G with r4_10|b4_10
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 4769427563280 1 3 2 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e30 G with r3_6|b3_6
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 151068009242640 1 3 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                          · exact Or.inr (fast10 130131221020705 0 1 5 4 9 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 111327568763425 0 1 5 9 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 88615496714785 0 1 5 4 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111778540552225 0 1 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 57197817504000 2 3 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 10477123150080 2 3 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                · exact Or.inr (fast10 148848975557665 0 1 3 2 5 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e16 G with r1_8|b1_8
      · exact Or.inl (fast9 9905073649680 1 8 7 6 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_1 G r1_10))
      · exact Or.inr (fast10 426618952225 0 1 8 6 7 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_488 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b6_8 : G.blue 6 8) (r3_5 : G.red 3 5) (r1_10 : G.red 1 10) (r3_10 : G.red 3 10) (b7_9 : G.blue 7 9) (r2_10 : G.red 2 10) (b0_9 : G.blue 0 9) (_b0_7 : G.blue 0 7) (r3_11 : G.red 3 11) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e49 G with r6_9|b6_9
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 6006917709840 1 4 5 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
      · rcases e28 G with r3_4|b3_4
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 7177041560865 0 1 4 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 3887063258145 0 1 10 2 3 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 167569309958160 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e20 G with r2_4|b2_4
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 167569306813200 1 4 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 167340583253520 1 8 9 6 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 167568233210640 1 3 2 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 59953449092385 0 1 11 3 2 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                          · exact Or.inr (fast10 589927232545 0 1 3 2 7 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                        · exact Or.inr (fast10 581273531425 0 1 3 2 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 167568236355600 1 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 727869371425 0 1 3 2 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 434672015905 0 1 7 6 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · rcases e23 G with r2_7|b2_7
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 6599372658465 0 1 4 5 3 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 167126898992400 1 4 6 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 167156956423440 1 4 6 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_1 G r1_11))
            · exact Or.inr (fast10 148797436998145 0 2 3 8 9 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · rcases e8 G with r0_10|b0_10
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 9896483715105 0 1 7 6 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
          · rcases e27 G with r2_11|b2_11
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 63187564511265 0 1 11 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e32 G with r3_8|b3_8
                · rcases e46 G with r5_10|b5_10
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 73667437946145 0 1 10 11 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10411005138465 0 1 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 150634502514465 0 1 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 62672303772705 0 1 11 2 3 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 97890899031585 0 1 4 5 11 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 111670029978145 0 1 7 6 10 11 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e30 G with r3_6|b3_6
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 9897051912225 0 1 4 5 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 151139903557665 0 1 4 5 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 167138657978145 0 1 8 3 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 113594176440865 0 1 7 6 9 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113951195594785 0 1 8 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 113938310705665 0 2 3 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 186252138053665 0 1 7 6 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e21 G with r2_5|b2_5
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 62672303772705 0 1 11 2 3 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 76382604401185 0 1 7 11 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 709551023905 0 1 7 6 8 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_0 G b0_9))
            · rcases e40 G with r4_10|b4_10
              · rcases e2 G with r0_4|b0_4
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 10411005138465 0 1 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 9897020454945 0 1 4 6 7 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 59953449092385 0 1 11 3 2 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e47 G with r5_11|b5_11
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 150634509852705 0 1 4 6 7 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 115448776783905 0 1 6 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 362982840865 0 1 6 8 9 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 158764347361825 0 1 7 6 8 9 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167560438876705 0 1 7 6 8 9 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 62674433359905 0 1 11 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 57755878162945 0 2 11 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 167470243973665 0 1 7 6 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
        · rcases e28 G with r3_4|b3_4
          · rcases e21 G with r2_5|b2_5
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 73667437942305 0 1 10 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e32 G with r3_8|b3_8
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 9930557126160 1 7 6 4 5 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_1 G r1_10))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 131980054455585 0 1 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 113902535988240 1 4 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 167495137915920 1 4 5 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 75892081784865 0 1 4 11 10 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 167568152351760 1 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 111052976190480 1 4 5 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_1 G r1_6))
                                    · exact Or.inr (fast10 169687765772065 0 1 6 8 9 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 76416871209505 0 1 7 11 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 57196088485665 0 1 11 10 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 167155870164240 1 6 4 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 169687765775905 0 1 6 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 589391349025 0 1 7 3 2 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · exact Or.inr (fast10 169759462653985 0 1 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e2 G with r0_4|b0_4
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 3300555052065 0 1 10 2 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 59953449092385 0 1 11 3 2 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                      · exact Or.inr (fast10 169687723160065 0 2 3 8 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169623294207745 0 4 5 9 8 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e39 G with r4_9|b4_9
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 167568153588240 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                · exact Or.inr (fast10 169696426984225 0 1 2 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169696426197505 0 2 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169739377979905 0 2 3 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e31 G with r3_7|b3_7
    · rcases e20 G with r2_4|b2_4
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (fast9 10412443714320 1 4 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_1 G r1_10))
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 111052973110305 0 1 4 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 8836157237025 0 1 4 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e40 G with r4_10|b4_10
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 8350540650000 1 4 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e28 G with r3_4|b3_4
                  · rcases e21 G with r2_5|b2_5
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167127176931105 0 1 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 3300272919585 0 1 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 10412124952080 1 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 6005246664960 2 3 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 3300805481505 0 1 10 2 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                · exact Or.inr (fast10 57756119771425 0 1 11 10 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 9897022547745 0 1 4 6 7 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_10 (r10_0 G r0_10))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 111052976190480 1 4 5 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_1 G r1_6))
                                  · exact Or.inr (fast10 169622873768065 0 5 4 9 8 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 129993784164385 0 1 9 4 5 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 3661577490465 0 1 10 8 9 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                        · exact Or.inr (fast10 53284530333985 0 1 11 7 6 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 53284531866145 0 1 11 7 6 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 53190040525345 0 1 11 7 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57701147410465 0 1 11 10 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
      · exact Or.inr (fast10 53284530883105 0 1 11 7 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
    · rcases e47 G with r5_11|b5_11
      · rcases e20 G with r2_4|b2_4
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 76373246419200 2 3 5 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4))
          · rcases e50 G with r6_10|b6_10
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 113252253188880 1 4 2 3 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 131941552837665 0 1 4 2 3 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                · rcases e40 G with r4_10|b4_10
                  · rcases e58 G with r9_10|b9_10
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 131980056548385 0 1 4 2 3 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 80266365392400 1 4 5 11 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_1 G r1_10))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e38 G with r4_8|b4_8
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 165287521650465 0 1 4 8 9 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 111050749089825 0 1 4 6 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 111050751178785 0 1 4 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 150634222482960 1 4 6 7 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 80844172711440 1 4 5 11 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e54 G with r7_10|b7_10
                                              · rcases e2 G with r0_4|b0_4
                                                · rcases e17 G with r1_9|b1_9
                                                  · exact Or.inl (fast9 5720905446945 0 1 9 8 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                  · rcases e16 G with r1_8|b1_8
                                                    · exact Or.inl (fast9 5785329956385 0 1 8 9 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e8 G with r0_10|b0_10
                                                      · rcases e25 G with r2_9|b2_9
                                                        · exact Or.inl (fast9 10411005138465 0 1 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e14 G with r1_6|b1_6
                                                            · exact Or.inl (fast9 150633150965025 0 1 6 4 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e39 G with r4_9|b4_9
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 9897875227425 0 1 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                · rcases e22 G with r2_6|b2_6
                                                                  · exact Or.inl (fast9 9897873987105 0 1 4 5 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                  · rcases e42 G with r5_6|b5_6
                                                                    · exact Or.inl (fast9 9897876083745 0 1 4 2 3 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                                    · exact Or.inr (fast10 53293118171425 0 1 11 7 6 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 580955756065 0 1 6 7 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 564057778465 0 1 8 6 7 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 169832754459265 0 2 3 7 6 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                                                · exact Or.inr (fast10 53357462574625 0 1 11 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 57828792362785 0 1 11 10 7 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 176429480887585 0 1 7 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186325084947745 0 1 7 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 129743789985825 0 1 4 6 7 10 11 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 53284530333985 0 1 11 7 6 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 57837380200225 0 1 11 10 7 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 57219858069025 0 1 11 10 5 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 52821811820065 0 1 11 4 5 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e54 G with r7_10|b7_10
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 113902538081040 1 4 2 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 234197719585 0 1 9 5 4 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 653814875425 0 1 7 3 2 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                · exact Or.inr (fast10 57893316984865 0 1 11 10 7 6 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 76520117174305 0 1 7 11 10 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                          · exact Or.inr (fast10 589391352865 0 1 7 2 3 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · exact Or.inr (fast10 57546236795425 0 1 11 10 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 76455693647905 0 1 7 11 10 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
            · exact Or.inr (fast10 57683642194465 0 1 11 10 6 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 53284530883105 0 1 11 7 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
      · exact Or.inr (fast10 53148194478625 0 1 11 5 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_489 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (_r1_4 : G.red 1 4) (b6_8 : G.blue 6 8) (r3_5 : G.red 3 5) (r1_10 : G.red 1 10) (r3_10 : G.red 3 10) (_b7_9 : G.blue 7 9) (r2_10 : G.red 2 10) (b0_9 : G.blue 0 9) (b0_7 : G.blue 0 7) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e16 G with r1_8|b1_8
    · rcases e13 G with r1_5|b1_5
      · rcases e23 G with r2_7|b2_7
        · exact Or.inl (fast9 4412945290785 0 1 8 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
        · rcases e41 G with r4_11|b4_11
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 148721833174305 0 1 8 9 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 148803440689185 0 1 5 3 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 111053227111440 1 5 3 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                · rcases e50 G with r6_10|b6_10
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 148435516342305 0 1 5 3 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 6611121303585 0 1 8 7 6 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 6884925468705 0 1 8 9 6 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 5785329956385 0 1 8 9 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 148868733901345 0 1 7 6 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 113937707717665 0 1 7 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 113976486679585 0 1 7 2 3 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 70886982234625 0 2 3 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 141035823995425 0 1 5 9 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e42 G with r5_6|b5_6
      · rcases e37 G with r4_7|b4_7
        · exact Or.inl (fast9 3300806710305 0 1 10 2 3 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
        · exact Or.inr (fast10 141027135887905 0 1 8 9 5 4 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 141027236157985 0 1 8 9 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 70950017708545 0 2 3 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))

theorem b910_490 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b6_8 : G.blue 6 8) (r3_5 : G.red 3 5) (r1_10 : G.red 1 10) (r3_10 : G.red 3 10) (b7_9 : G.blue 7 9) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e13 G with r1_5|b1_5
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 3659321144865 0 1 10 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
      · rcases e41 G with r4_11|b4_11
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 150634538415120 1 5 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 148803440689185 0 1 5 3 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
            · rcases e15 G with r1_7|b1_7
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 148804309942305 0 1 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 113250579873825 0 1 7 6 4 11 10 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_0 G r0_5))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e38 G with r4_8|b4_8
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 111703509910305 0 1 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 146741853242145 0 1 2 3 10 8 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 111053229208080 1 2 3 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                            · exact Or.inr (fast10 150931435958785 0 2 3 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                      · exact Or.inr (fast10 74184129053185 0 2 10 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 93013550301985 0 1 2 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
              · rcases e9 G with r0_11|b0_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 167155836605985 0 1 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e38 G with r4_8|b4_8
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 113902537101345 0 1 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 167486645563425 0 1 4 8 9 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167144390357025 0 1 4 8 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 111070404636705 0 1 4 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 167155888177185 0 1 6 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 167489279387425 0 1 6 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 76593091343905 0 1 7 11 10 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 572110838305 0 1 7 6 8 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 151067757148705 0 1 7 6 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 186252129237025 0 1 7 6 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e14 G with r1_6|b1_6
          · rcases e31 G with r3_7|b3_7
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 73669292942625 0 1 10 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e32 G with r3_8|b3_8
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 8350825930785 0 1 4 6 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167157241700385 0 1 4 6 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 75868319342625 0 1 5 11 10 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 298291126305 0 1 6 9 8 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 225358467105 0 1 9 8 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 9930807801360 1 6 7 5 4 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_1 G r1_10))
                                · exact Or.inr (fast10 123370344090145 0 1 9 8 6 7 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (fast10 74395148419585 0 2 10 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 158764346378785 0 1 7 6 8 9 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 169751409598720 2 3 8 6 7 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
            · exact Or.inr (fast10 169759462662400 2 3 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
          · exact Or.inr (fast10 150977821215265 0 1 6 7 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
    · exact Or.inr (fast10 150931428608545 0 1 5 9 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · exact Or.inr (fast10 74248552579585 0 2 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))

theorem b910_491 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b6_8 : G.blue 6 8) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e21 G with r2_5|b2_5
    · rcases e2 G with r0_4|b0_4
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167568153464865 0 1 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e40 G with r4_10|b4_10
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57608405348385 0 1 11 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e31 G with r3_7|b3_7
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 111274140115200 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 10411005142305 0 1 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e20 G with r2_4|b2_4
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 113903125401600 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 289776686625 0 1 8 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 4834390667520 2 5 4 10 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7))
                              · exact Or.inr (fast10 105842897623585 0 1 8 9 5 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 74112216074785 0 1 10 11 5 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 74174178069025 0 1 10 11 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · exact Or.inr (fast10 53210424842785 0 1 11 6 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e47 G with r5_11|b5_11
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 132147560662305 0 1 9 3 2 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                  · exact Or.inr (fast10 186325428875905 0 2 3 7 6 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 53148194478625 0 1 11 5 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 179665332600865 0 1 10 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 74248552579105 0 1 10 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 74248551926305 0 1 10 11 7 6 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
  · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_492 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (b6_8 : G.blue 6 8) (b3_5 : G.blue 3 5) (r1_11 : G.red 1 11) (r0_10 : G.red 0 10) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 10309331027745 0 1 4 6 7 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
    · rcases e13 G with r1_5|b1_5
      · exact Or.inl (fast9 10412698632225 0 1 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 63189253619745 0 1 11 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
        · exact Or.inr (fast10 88615496714785 0 1 5 4 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
  · rcases e14 G with r1_6|b1_6
    · rcases e21 G with r2_5|b2_5
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 10411005142305 0 1 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 9896483718945 0 1 7 6 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
          · rcases e39 G with r4_9|b4_9
            · rcases e41 G with r4_11|b4_11
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 150634223830305 0 1 6 7 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e2 G with r0_4|b0_4
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 151068009234465 0 1 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 9897020458785 0 1 4 6 7 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167125823288865 0 1 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 10183374112545 0 1 8 9 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 5498691217185 0 1 6 7 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 186107380655905 0 1 8 9 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186230595146785 0 1 7 2 3 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 10183374112545 0 1 8 9 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 564060124705 0 1 8 6 7 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 10183374112545 0 1 8 9 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 105567419341345 0 1 8 6 7 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · rcases e39 G with r4_9|b4_9
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 5723195074320 1 4 9 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6))
          · rcases e16 G with r1_8|b1_8
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 10185347530785 0 1 8 9 4 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_0 G r0_10))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 10183468484385 0 1 8 9 4 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                · rcases e9 G with r0_11|b0_11
                  · rcases e40 G with r4_10|b4_10
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 57610946936865 0 1 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 167560683651105 0 1 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 10412130435105 0 1 6 7 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 167422120392225 0 1 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 167568149267745 0 1 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 165223097137185 0 1 4 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 167415510269985 0 1 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 167568149398305 0 1 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 167568199667745 0 1 6 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 167413530588705 0 1 8 9 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 518236955425 0 1 2 4 5 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                            · rcases e2 G with r0_4|b0_4
                                              · rcases e7 G with r0_9|b0_9
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 111703511744625 0 5 4 3 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                                                  · exact Or.inr (fast10 167424110363425 0 1 2 9 8 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 106280984265505 0 1 2 3 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 581273535265 0 1 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 95285866144000 2 3 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 164334039221025 0 1 2 3 10 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 167415510269985 0 1 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 76520876089600 2 3 4 11 10 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                                    · exact Or.inr (fast10 111641136144640 2 3 4 5 10 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6))
                                  · exact Or.inr (fast10 518238061345 0 1 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 74248551926305 0 1 10 11 7 6 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111641135161600 2 3 5 4 10 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 4987900342800 1 2 3 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_1 G r1_8))
                      · exact Or.inr (fast10 176366797472545 0 1 2 3 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 186189101412865 0 2 3 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e28 G with r3_4|b3_4
              · rcases e9 G with r0_11|b0_11
                · rcases e46 G with r5_10|b5_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 10330520911905 0 1 6 7 8 9 4 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_10 (r10_0 G r0_10))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 167125825508385 0 1 6 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 167126899249185 0 1 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 167568149267745 0 1 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 167569273454625 0 1 6 7 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 167422120392225 0 1 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 167568199667745 0 1 6 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 564057774625 0 1 8 6 7 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 564057778465 0 1 8 6 7 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 113264001813025 0 1 8 6 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113264000277025 0 1 8 6 7 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e30 G with r3_6|b3_6
                  · rcases e46 G with r5_10|b5_10
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10411068053025 0 1 4 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e2 G with r0_4|b0_4
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 7722410525985 0 1 6 3 2 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 113249756988705 0 1 6 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 10411085021985 0 1 2 3 6 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 176366797472545 0 1 2 3 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 175936162400545 0 1 8 6 7 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 426621175585 0 1 8 6 7 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 186107380655905 0 1 8 9 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185831767701025 0 1 8 6 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176212178662945 0 1 8 9 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 426618952225 0 1 8 6 7 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · rcases e18 G with r1_10|b1_10
          · rcases e9 G with r0_11|b0_11
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 167127176934945 0 1 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e46 G with r5_10|b5_10
                · rcases e16 G with r1_8|b1_8
                  · rcases e31 G with r3_7|b3_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10412124821025 0 1 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 10412410232865 0 1 4 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 9931373897505 0 1 4 6 7 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 150634502514465 0 1 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 167127465357345 0 1 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 158701309921825 0 1 5 4 9 8 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e22 G with r2_6|b2_6
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 10411068056865 0 1 4 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 167568216360225 0 1 4 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 8349483754785 0 1 4 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 167125859054625 0 1 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 444936305185 0 1 3 5 4 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 8350295457825 0 1 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 165223155105825 0 1 6 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 6086006630160 1 6 4 5 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 166314019149345 0 1 8 9 3 2 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_4 G r4_10) r4_11 (r11_0 G r0_11))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 164948226880545 0 1 3 2 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 165506620588065 0 1 6 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 163828961129505 0 1 3 2 10 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 113638546612480 2 3 5 4 9 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_2 G b2_8))
                                        · exact Or.inr (fast10 444936305185 0 1 3 5 4 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 169696426205440 2 3 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                                  · exact Or.inr (fast10 130431869858305 0 2 3 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 106280983540225 0 2 3 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 426619935265 0 1 8 6 7 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e28 G with r3_4|b3_4
                  · rcases e17 G with r1_9|b1_9
                    · rcases e15 G with r1_7|b1_7
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 167155882808865 0 1 6 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 113903120175120 1 7 6 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 57700894777600 2 3 11 10 5 4 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_2 G b2_8))
                      · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 132166437571105 0 1 9 8 6 7 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 150931436151040 2 3 4 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
            · exact Or.inr (fast10 176366796747265 0 2 3 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 74248551926305 0 1 10 11 7 6 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
    · rcases e39 G with r4_9|b4_9
      · rcases e57 G with r8_11|b8_11
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 74103621361920 2 3 10 11 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7))
          · rcases e46 G with r5_10|b5_10
            · rcases e2 G with r0_4|b0_4
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 58291305146145 0 1 11 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 61933436178465 0 1 11 8 9 4 5 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_0 G r0_3))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 57176870180385 0 1 11 10 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 151076632461345 0 1 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 10185095872545 0 1 8 9 4 7 6 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_0 G r0_10))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 10185347530785 0 1 8 9 4 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_0 G r0_10))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 116029699325985 0 1 4 7 6 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                  · rcases e18 G with r1_10|b1_10
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 5787877834785 0 1 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 63032940463905 0 1 11 8 9 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                          · exact Or.inr (fast10 363518728225 0 1 6 8 9 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
                                      · exact Or.inr (fast10 94559132952865 0 1 6 7 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 74150018328865 0 1 10 11 6 7 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 95040168831265 0 1 6 7 11 10 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 63032940463905 0 1 11 8 9 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 426618956065 0 1 8 6 7 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 94559132952865 0 1 6 7 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 362981861665 0 1 6 8 9 5 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 362448324385 0 1 6 8 9 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e7 G with r0_9|b0_9
              · rcases e28 G with r3_4|b3_4
                · rcases e16 G with r1_8|b1_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 8349420840225 0 1 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 151139899360545 0 1 4 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 95147541924385 0 1 6 7 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 113594427546145 0 1 6 7 9 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113264000277025 0 1 8 6 7 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 94559131965985 0 1 6 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111778541351425 0 2 3 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 88468868864545 0 1 6 7 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · rcases e52 G with r7_8|b7_8
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 151141308629025 0 1 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
          · exact Or.inr (fast10 88374380042785 0 1 6 7 11 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 434924657185 0 1 6 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_493 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) (r2_10 : G.red 2 10) (r6_8 : G.red 6 8) (r8_11 : G.red 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · exact Or.inl (fast9 133076145742080 2 3 7 6 4 5 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
  · rcases e49 G with r6_9|b6_9
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 150664068276480 2 3 7 5 4 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 r8_11 (r11_10 G) (r10_2 G r2_10))
      · rcases e34 G with r3_10|b3_10
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 74101198168320 2 3 10 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
          · rcases e58 G with r9_10|b9_10
            · rcases e10 G with r1_2|b1_2
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 5523455361825 0 1 2 3 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 4831965622800 1 2 3 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 6004499104545 0 1 2 3 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 6006914433825 0 1 2 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 9446075941665 0 1 2 3 7 6 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 151076632277520 1 2 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e38 G with r4_8|b4_8
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167155916489505 0 1 2 3 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 5940091306785 0 1 2 3 10 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 148885125219105 0 1 2 3 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 76528574988385 0 6 7 11 10 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 5940091306785 0 1 2 3 10 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 75868894868065 0 2 3 11 10 1 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 111630646002465 0 1 2 3 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                · exact Or.inr (fast10 76592998514785 0 6 7 11 10 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 73668732024865 0 1 10 11 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e6 G with r0_8|b0_8
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 8836445663265 0 1 5 4 6 7 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 8836159334145 0 5 4 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 8286116009505 0 1 6 7 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 6086086505505 0 1 3 2 10 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 151075561939200 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 6636597245985 0 1 7 6 4 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151124162134785 0 8 2 3 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 9905892521985 0 8 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 88404444355105 0 1 6 7 11 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169327060136545 0 2 3 5 4 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 151076347388160 2 3 7 6 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                              · exact Or.inr (fast10 88550471567905 0 1 6 7 11 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e28 G with r3_4|b3_4
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57213394052385 0 1 11 10 2 3 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 r6_8 (r8_0 G r0_8))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 8835620497185 0 1 7 6 4 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 151076884128000 2 3 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 10476304277760 2 3 7 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 113838141949185 0 6 4 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 92941387497505 0 1 4 10 11 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 167470495631905 0 1 6 7 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 88477941340705 0 1 4 5 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113250827541025 0 1 6 7 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 94559132952865 0 1 6 7 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · rcases e35 G with r3_11|b3_11
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 63033049555200 2 3 11 8 9 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e4 G with r0_6|b0_6
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 59953599497505 0 1 11 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 7177846670625 0 1 7 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 7731095557665 0 1 5 4 3 2 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 7177043657985 0 5 4 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 5721047987745 0 1 9 8 10 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 10476304277760 2 3 7 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 151076884128000 2 3 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 151076632408320 2 4 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                          · exact Or.inr (fast10 130405950030625 0 1 2 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 6887131084065 0 1 8 9 2 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 130396079857920 2 3 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                    · exact Or.inr (fast10 130403805774625 0 1 2 3 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 71030980114465 0 1 7 11 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e11 G with r1_3|b1_3
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 5523455357985 0 1 3 2 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 4831965618960 1 3 2 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 6004499100705 0 1 3 2 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 6006914429985 0 1 3 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 10476304277760 2 3 7 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                                      · rcases e33 G with r3_9|b3_9
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 151076347388160 2 3 7 6 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                          · exact Or.inr (fast10 148733012672545 0 1 4 9 8 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 148780257133345 0 1 2 3 9 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 148436660073025 0 2 3 1 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 148436660077345 0 1 2 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 123808430179105 0 1 2 3 6 7 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 151076347388160 2 3 7 6 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                    · exact Or.inr (fast10 88623973679905 0 1 2 3 11 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e14 G with r1_6|b1_6
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 148473848550945 0 1 6 7 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                · rcases e11 G with r1_3|b1_3
                  · rcases e28 G with r3_4|b3_4
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 5523455357985 0 1 3 2 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 4831965618960 1 3 2 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 6004499100705 0 1 3 2 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 111699348698145 0 1 3 2 10 11 8 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) r6_9 (r9_0 G r0_9))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167157275046945 0 1 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 94783636776720 1 3 9 8 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_1 G r1_6))
                                    · exact Or.inr (fast10 113800800082465 0 1 4 5 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 151322270651425 0 1 5 2 3 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132604435301665 0 1 4 5 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 132602826802465 0 1 4 3 2 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132604436165665 0 1 3 2 5 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · rcases e1 G with r0_3|b0_3
                · rcases e6 G with r0_8|b0_8
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 8836445663265 0 1 5 4 6 7 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 4831965618945 0 3 2 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 151075561939200 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 95040168827425 0 1 6 7 11 10 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e40 G with r4_10|b4_10
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 5523455357985 0 1 3 2 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 132604517089345 0 5 4 1 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 97419579031585 0 1 6 7 11 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 132604436165665 0 1 3 2 5 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 95040168831265 0 1 6 7 11 10 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · rcases e16 G with r1_8|b1_8
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 75881485727265 0 1 8 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e33 G with r3_9|b3_9
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 10412412330240 2 5 4 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                · exact Or.inr (fast10 148436657857825 0 1 4 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148780255240225 0 1 4 5 9 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 132230774037025 0 1 8 9 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e33 G with r3_9|b3_9
      · rcases e35 G with r3_11|b3_11
        · rcases e24 G with r2_8|b2_8
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 148473603498240 2 3 7 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
            · rcases e6 G with r0_8|b0_8
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 40352643105 0 1 5 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 8836159334145 0 5 4 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 148473848550945 0 1 6 7 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 8835620497185 0 1 7 6 4 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 150664602927360 2 5 4 3 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 150785111650560 2 9 8 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10))
                                · exact Or.inr (fast10 150995860652065 0 1 4 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · exact Or.inr (fast10 111671167355425 0 1 4 5 10 11 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (fast10 70885586278945 0 1 5 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94559131965985 0 1 6 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111714117025825 0 1 4 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 88551073188385 0 1 4 5 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · exact Or.inr (fast10 141083069880865 0 1 4 5 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 88512418519585 0 1 4 5 11 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_494 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) (r2_10 : G.red 2 10) (r6_8 : G.red 6 8) (b8_11 : G.blue 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e22 G with r2_6|b2_6
    · rcases e13 G with r1_5|b1_5
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 8349503718945 0 1 5 4 6 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 8349485851920 1 5 4 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 9897302587425 0 1 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
            · rcases e29 G with r3_5|b3_5
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167155936019745 0 1 5 3 2 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 8834835052065 0 1 5 4 6 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 6893575829520 1 5 4 9 8 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_1 G r1_6))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167155935167760 1 5 4 3 2 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 6006664868880 1 5 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e21 G with r2_5|b2_5
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 111566223590160 1 5 2 3 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 113284210709520 1 5 4 2 3 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_1 G r1_6))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 148434157082145 0 1 5 4 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 95137973682960 1 5 2 3 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                          · exact Or.inr (fast10 53190040529185 0 1 11 7 6 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 176512250893345 0 1 4 2 3 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 148434157082145 0 1 5 4 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 169840191284065 0 3 2 5 4 1 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 663694304545 0 1 4 5 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 111566223586320 1 5 3 2 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 7177043658000 1 5 4 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                      · exact Or.inr (fast10 141083069880865 0 1 4 5 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 7177043658000 1 5 4 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                      · exact Or.inr (fast10 141083069880865 0 1 4 5 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 169670120538145 0 1 4 5 9 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 10411911225600 2 3 7 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 88185887037985 0 1 9 8 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 169739377979905 0 2 3 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169541808488545 0 8 9 5 4 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169840191287905 0 2 3 5 4 1 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e33 G with r3_9|b3_9
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 150856522932480 2 3 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e3 G with r0_5|b0_5
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57174732068385 0 1 11 10 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167127179028225 0 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3300272919585 0 1 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 223432177185 0 1 9 8 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 287890232865 0 1 8 9 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e23 G with r2_7|b2_7
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 654565393665 0 5 4 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 10411593457920 2 7 6 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                · exact Or.inr (fast10 149159923757665 0 2 3 5 4 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e49 G with r6_9|b6_9
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 7722445062945 0 1 2 3 6 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 8066025661185 0 3 2 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 123516821416225 0 1 4 5 9 8 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 88470290893345 0 1 4 5 11 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                              · exact Or.inr (fast10 148724254116385 0 1 8 9 5 4 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact Or.inr (fast10 105851485461025 0 1 5 9 8 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 74101078661665 0 1 10 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e30 G with r3_6|b3_6
              · rcases e2 G with r0_4|b0_4
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57176618525985 0 1 11 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 5721031276065 0 1 9 8 10 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3741051343905 0 1 10 2 3 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167568199537665 0 4 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 10411593457920 2 7 6 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 9238525596705 0 1 6 2 3 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                · exact Or.inr (fast10 88468868864545 0 1 6 7 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 92865791498785 0 1 4 10 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e51 G with r6_11|b6_11
                            · rcases e28 G with r3_4|b3_4
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 94570952623905 0 1 8 6 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_0 G r0_4))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 113902616720385 0 4 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 10411845116160 2 6 7 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                      · exact Or.inr (fast10 74103494543905 0 1 10 11 8 9 5 4 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 141465221289505 0 1 4 5 3 2 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 88185890244385 0 1 9 8 11 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 123517224028705 0 1 4 5 9 8 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact Or.inr (fast10 74103628237345 0 1 10 11 8 9 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · rcases e23 G with r2_7|b2_7
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 111276563308800 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167568199406625 0 1 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167568987935760 1 6 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 10412124824865 0 1 6 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 10411593457920 2 7 6 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 10266103783680 2 3 6 7 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 7179361132800 2 3 6 5 4 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 7178014463265 0 1 6 7 2 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 8350574457360 1 2 3 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 169327062229825 0 3 2 1 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 88186005002785 0 1 9 8 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 5723454316800 2 3 9 8 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                                    · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 92865791498785 0 1 4 10 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 10411593457920 2 7 6 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                        · exact Or.inr (fast10 88468868864545 0 1 6 7 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 5723161400865 0 1 9 8 10 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e54 G with r7_10|b7_10
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57174714193185 0 1 11 10 2 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 10267240177920 2 3 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 8351110935585 0 1 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167125872621345 0 1 3 5 4 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e49 G with r6_9|b6_9
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 98372035027200 2 3 5 4 11 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 10340221067520 2 3 5 4 6 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_2 G r2_10))
                                              · rcases e50 G with r6_10|b6_10
                                                · rcases e35 G with r3_11|b3_11
                                                  · rcases e18 G with r1_10|b1_10
                                                    · exact Or.inl (fast9 3659421683745 0 1 10 8 9 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 74185097677345 0 1 10 11 4 5 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 176293111109665 0 1 4 5 9 8 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186188849938465 0 1 4 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 88470290893345 0 1 4 5 11 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 176293647972385 0 1 4 5 9 8 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 106134290117665 0 1 3 2 7 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 123517224028705 0 1 4 5 9 8 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact Or.inr (fast10 132313182833185 0 1 4 5 9 8 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_0 G b0_2))
                        · exact Or.inr (fast10 88185889261345 0 1 9 8 11 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 123516821416225 0 1 4 5 9 8 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 105851485461025 0 1 5 9 8 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e46 G with r5_10|b5_10
          · rcases e37 G with r4_7|b4_7
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 151140788609280 2 3 7 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e42 G with r5_6|b5_6
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 10192872218880 2 3 7 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 5723194947105 0 1 9 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57176635237665 0 1 11 10 2 3 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 10411878785280 2 3 7 6 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 8350547124480 2 3 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 9896519484705 0 1 7 3 2 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 9930087482145 0 1 2 3 5 4 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_0 G r0_10))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 8349454390785 0 6 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 9908563310625 0 1 8 6 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                                          · rcases e35 G with r3_11|b3_11
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 9897274463265 0 1 6 2 3 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · rcases e20 G with r2_4|b2_4
                                                · rcases e47 G with r5_11|b5_11
                                                  · exact Or.inl (fast9 150634476487425 0 6 2 3 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                                  · exact Or.inr (fast10 88511816899105 0 1 6 7 11 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 88468869417505 0 1 6 7 11 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                            · rcases e50 G with r6_10|b6_10
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 10412446982400 2 3 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                                · exact Or.inr (fast10 141083069880865 0 1 4 5 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 148710390733345 0 1 4 9 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 70803350067745 0 1 7 11 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 5499863381025 0 1 3 2 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 169840193385025 0 2 3 1 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 105898731346465 0 1 4 5 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167156743676160 2 3 7 4 5 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                      · exact Or.inr (fast10 141083673847585 0 1 4 5 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 123696757053985 0 1 4 5 6 7 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 106134282476065 0 1 5 4 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 111630499420705 0 1 4 5 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 123516972370465 0 1 4 5 9 8 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
  · exact Or.inr (fast10 132310766950945 0 1 4 5 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_495 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) (r2_10 : G.red 2 10) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e8 G with r0_10|b0_10
    · rcases e13 G with r1_5|b1_5
      · exact Or.inl (fast9 9897302587425 0 1 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
      · rcases e33 G with r3_9|b3_9
        · rcases e40 G with r4_10|b4_10
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 150634504611585 0 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 167156711235840 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e35 G with r3_11|b3_11
                · rcases e14 G with r1_6|b1_6
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 111669200324385 0 1 6 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 115448776783905 0 1 6 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 10412124821025 0 1 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 88615497697825 0 1 4 5 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 113903125401600 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 167277534593280 2 9 8 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11))
                          · exact Or.inr (fast10 87997022444065 0 1 4 5 11 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 88615497697825 0 1 4 5 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (fast10 131960272886305 0 1 5 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 140760947333665 0 1 4 5 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 150634504611585 0 5 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
            · exact Or.inr (fast10 93013550497825 0 1 4 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
        · rcases e47 G with r5_11|b5_11
          · rcases e37 G with r4_7|b4_7
            · rcases e18 G with r1_10|b1_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 167569038516480 2 3 7 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e35 G with r3_11|b3_11
                  · rcases e46 G with r5_10|b5_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 108851810030625 0 1 10 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 115448776783905 0 1 6 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 108854201766945 0 1 10 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 167156711235840 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                              · exact Or.inr (fast10 299194856065 0 2 3 9 8 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 70950007839265 0 1 4 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92910463785505 0 1 5 10 11 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 141083069880865 0 1 4 5 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 581266872865 0 1 5 4 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 70950010788385 0 1 5 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 169696427180065 0 1 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 158701310904865 0 1 4 5 9 8 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_496 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) (b2_10 : G.blue 2 10) (r6_9 : G.red 6 9) (r7_8 : G.red 7 8) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · exact Or.inl (fast9 444616445985 0 1 5 4 6 9 8 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_0 G r0_3))
  · rcases e48 G with r6_8|b6_8
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 57610661302305 0 1 11 10 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
      · rcases e33 G with r3_9|b3_9
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 113903125401600 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
          · rcases e4 G with r0_6|b0_6
            · rcases e27 G with r2_11|b2_11
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73703668868385 0 1 10 11 2 3 7 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 r7_8 (r8_6 G r6_8) (r6_0 G r0_6))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167143844225280 2 3 7 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 76375406945025 0 3 2 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 75892230988545 0 3 2 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · exact Or.inr (fast10 151068768143905 0 1 4 5 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e21 G with r2_5|b2_5
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 6629437547265 0 3 2 5 4 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 14117525025 0 1 8 7 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 581586723585 0 3 2 5 4 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · exact Or.inr (fast10 150922740501025 0 1 8 9 5 4 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · rcases e14 G with r1_6|b1_6
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167569273147425 0 1 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 7176946225185 0 1 6 4 5 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 95137871204385 0 1 6 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 434925760545 0 1 6 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 581487071265 0 1 6 4 5 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 130314726838305 0 1 6 7 8 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 509009498145 0 1 6 4 5 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                                          · rcases e35 G with r3_11|b3_11
                                            · exact Or.inl (fast9 148804561047585 0 1 6 7 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                            · rcases e58 G with r9_10|b9_10
                                              · rcases e22 G with r2_6|b2_6
                                                · exact Or.inl (fast9 4756256888865 0 1 8 10 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                                · exact Or.inr (fast10 123581396879905 0 1 4 5 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 184052237965345 0 1 4 5 8 9 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 76375306309665 0 1 6 11 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 150922589112865 0 1 8 9 5 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 123435369237025 0 1 8 9 5 4 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 185818912356385 0 1 4 5 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186186836703265 0 1 4 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e32 G with r3_8|b3_8
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 434925760545 0 1 6 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 75892130353185 0 1 6 11 10 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 151068768143905 0 1 4 5 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 150978422835745 0 1 4 5 9 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 176504101365025 0 1 4 5 2 3 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176267190307105 0 1 4 5 9 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e58 G with r9_10|b9_10
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 7176946225185 0 1 6 4 5 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 94588115392545 0 1 6 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 6971856033825 0 1 6 7 9 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 76308734318625 0 1 6 11 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 150978422835745 0 1 4 5 9 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · exact Or.inr (fast10 186324279837985 0 1 4 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 509009498145 0 1 6 4 5 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 370331369505 0 1 7 3 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 186093153974305 0 1 7 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186397292184865 0 1 4 3 2 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186105233569825 0 1 8 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e24 G with r2_8|b2_8
                      · rcases e53 G with r7_9|b7_9
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3799049594145 0 1 10 8 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 6006667157505 0 3 4 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 362515276545 0 3 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 76375407140865 0 3 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167569558544385 0 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e29 G with r3_5|b3_5
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 18631594785 0 1 2 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 111551189099265 0 3 2 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e15 G with r1_7|b1_7
                                                · exact Or.inl (fast9 580777170465 0 1 7 4 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 15190152225 0 1 8 2 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                                  · rcases e35 G with r3_11|b3_11
                                                    · exact Or.inl (fast9 167569560637440 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                                    · rcases e40 G with r4_10|b4_10
                                                      · exact Or.inl (fast9 6006666174465 0 3 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 96758158419745 0 1 6 7 11 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 151115260037665 0 1 6 7 4 5 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                        · rcases e16 G with r1_8|b1_8
                                          · rcases e54 G with r7_10|b7_10
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 113608478441505 0 1 8 3 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 15191135265 0 1 8 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                · rcases e57 G with r8_11|b8_11
                                                  · exact Or.inl (fast9 75880915832865 0 1 8 11 10 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 151076603955745 0 1 6 7 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 181420551665185 0 1 6 7 10 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 76528574559760 1 6 7 11 10 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_1 G b1_8))
                                    · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 150938874566145 0 6 7 9 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 74101078661665 0 1 10 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 98957177358625 0 1 6 7 11 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e34 G with r3_10|b3_10
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 73699648937985 0 3 10 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 150977821215265 0 1 6 7 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 132286607759905 0 1 4 5 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 151068768143905 0 1 4 5 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148733009462800 1 4 5 9 8 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 88477456701985 0 1 6 7 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e29 G with r3_5|b3_5
              · rcases e24 G with r2_8|b2_8
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 76512562974720 3 5 4 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3317166477345 0 1 10 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 589338918945 0 1 7 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 244954125345 0 1 9 2 3 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 8350295466240 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 167569560637440 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                    · exact Or.inr (fast10 146237634606625 0 1 4 5 10 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 40925283105 0 1 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 92911323972385 0 1 2 10 11 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 105761292524065 0 1 9 5 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 70884952218145 0 1 7 11 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 76528574988385 0 6 7 11 10 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 148780255217185 0 1 4 5 9 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148733009331745 0 1 5 9 8 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148436657853985 0 1 4 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · rcases e14 G with r1_6|b1_6
          · rcases e5 G with r0_7|b0_7
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 129764971026465 0 1 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
              · rcases e38 G with r4_8|b4_8
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 22606682145 0 1 6 7 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 148459894444065 0 1 6 5 4 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 509008515105 0 1 6 5 4 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e44 G with r5_8|b5_8
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167148373082145 0 1 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 22605699105 0 1 6 7 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 75903136038945 0 1 6 11 10 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 176405199676705 0 1 4 5 2 3 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 151066889124385 0 1 4 5 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 111602312714785 0 1 5 4 10 11 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e16 G with r1_8|b1_8
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 113252169449505 0 1 6 4 5 11 10 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_0 G r0_7))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 132375237660705 0 1 6 4 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                            · exact Or.inr (fast10 123696757053985 0 1 4 5 6 7 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 150922840771105 0 1 8 9 5 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 131943094262305 0 1 4 5 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e43 G with r5_7|b5_7
                  · rcases e8 G with r0_10|b0_10
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 113286529155105 0 1 6 4 5 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 10412667174945 0 1 6 4 5 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 151068767160865 0 1 5 4 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 169758585813025 0 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 53357458135585 0 1 11 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 167472053577505 0 1 4 5 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
          · exact Or.inr (fast10 148711534646800 1 4 5 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
    · exact Or.inr (fast10 150931428608545 0 1 5 9 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_497 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) (b2_10 : G.blue 2 10) (r6_9 : G.red 6 9) (r7_8 : G.red 7 8) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e24 G with r2_8|b2_8
    · exact Or.inl (fast9 131980929081600 2 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
    · rcases e5 G with r0_7|b0_7
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 113286529155105 0 1 6 4 5 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
        · exact Or.inr (fast10 148733009462800 1 4 5 9 8 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
      · exact Or.inr (fast10 167497823356705 0 1 4 5 9 8 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
  · rcases e48 G with r6_8|b6_8
    · rcases e53 G with r7_9|b7_9
      · rcases e6 G with r0_8|b0_8
        · rcases e14 G with r1_6|b1_6
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 131981174134305 0 1 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e42 G with r5_6|b5_6
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 590340187425 0 1 6 4 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 40858056225 0 1 6 4 5 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 113838163034145 0 1 6 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 9317226922785 0 1 2 3 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e32 G with r3_8|b3_8
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 129781082652705 0 1 6 4 5 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 7723484270625 0 1 6 7 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 165442196078625 0 1 6 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 9316908160545 0 1 6 7 3 2 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 59734564012065 0 1 11 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 8285870948385 0 1 7 6 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 8285870956800 2 3 7 6 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                                · exact Or.inr (fast10 167495139043105 0 1 4 5 9 8 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 141083673851425 0 1 4 5 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 167413535909665 0 1 8 9 5 4 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                              · exact Or.inr (fast10 92947395027745 0 1 2 10 11 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e30 G with r3_6|b3_6
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167632623912225 0 1 6 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 8285869973760 2 3 7 6 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 14622938145 0 1 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e13 G with r1_5|b1_5
                                            · exact Or.inl (fast9 590376886305 0 1 5 4 6 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e4 G with r0_6|b0_6
                                              · rcases e19 G with r1_11|b1_11
                                                · exact Or.inl (fast9 57198377989665 0 1 11 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                · rcases e35 G with r3_11|b3_11
                                                  · exact Or.inl (fast9 113839232274465 0 1 6 7 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e50 G with r6_10|b6_10
                                                    · rcases e38 G with r4_8|b4_8
                                                      · rcases e22 G with r2_6|b2_6
                                                        · rcases e29 G with r3_5|b3_5
                                                          · exact Or.inl (fast9 590345429025 0 1 6 4 5 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e2 G with r0_4|b0_4
                                                            · exact Or.inl (fast9 517057631265 0 1 6 2 3 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                            · rcases e51 G with r6_11|b6_11
                                                              · rcases e8 G with r0_10|b0_10
                                                                · exact Or.inl (fast9 10477086200865 0 1 6 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                · rcases e18 G with r1_10|b1_10
                                                                  · exact Or.inl (fast9 3888891585825 0 1 10 6 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                                                  · rcases e25 G with r2_9|b2_9
                                                                    · exact Or.inl (fast9 148885091665185 0 1 6 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                    · rcases e44 G with r5_8|b5_8
                                                                      · rcases e11 G with r1_3|b1_3
                                                                        · exact Or.inl (fast9 9317478577185 0 1 3 2 6 7 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                        · rcases e37 G with r4_7|b4_7
                                                                          · exact Or.inl (fast9 40324518945 0 1 6 2 3 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                                          · exact Or.inr (fast10 169670542308385 0 1 3 2 9 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                                                      · exact Or.inr (fast10 167422126957345 0 1 2 9 8 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                              · rcases e15 G with r1_7|b1_7
                                                                · exact Or.inl (fast9 39568557345 0 1 7 3 2 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                                · exact Or.inr (fast10 96757906761505 0 1 7 6 11 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 111052692105505 0 1 4 5 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 95210845979425 0 1 2 3 11 10 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 96758762390305 0 1 2 3 11 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 148436660069185 0 3 2 1 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 186251264672545 0 1 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 148721838237985 0 1 8 9 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 129744676102945 0 1 2 4 5 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                              · exact Or.inr (fast10 76381704923425 0 1 4 11 10 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 132310766954785 0 1 4 5 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e15 G with r1_7|b1_7
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 39568557345 0 1 7 3 2 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 132302179117345 0 1 4 8 9 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 76279432390945 0 1 7 11 10 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 130088272333345 0 1 4 5 9 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · exact Or.inr (fast10 131943094266145 0 1 4 5 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
          · rcases e40 G with r4_10|b4_10
            · rcases e24 G with r2_8|b2_8
              · rcases e57 G with r8_11|b8_11
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 113272054882560 2 3 7 6 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 9317481980160 2 3 5 4 6 7 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 40352643105 0 1 5 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 148886452895745 0 5 4 6 7 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                          · exact Or.inr (fast10 92360715871105 0 3 2 10 11 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 95040168831265 0 1 6 7 11 10 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 132310766954785 0 1 4 5 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 88477456705825 0 1 6 7 11 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 96758154111265 0 1 6 7 11 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · rcases e19 G with r1_11|b1_11
          · rcases e22 G with r2_6|b2_6
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 167569524802320 1 6 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e40 G with r4_10|b4_10
                · rcases e33 G with r3_9|b3_9
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 8066830967040 2 3 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                    · exact Or.inr (fast10 95220557416225 0 1 6 7 11 10 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 95219429377825 0 1 4 5 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 96758154111265 0 1 6 7 11 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
            · rcases e46 G with r5_10|b5_10
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 167414158721040 1 7 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                · exact Or.inr (fast10 130404677846305 0 1 7 6 2 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 111052692105505 0 1 4 5 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 93020410553185 0 3 2 10 11 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 132286607763745 0 1 4 5 9 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
    · rcases e27 G with r2_11|b2_11
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 167569021804800 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
        · exact Or.inr (fast10 150931425659425 0 1 4 9 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
      · exact Or.inr (fast10 158701310904865 0 1 4 5 9 8 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))
end WildCycles.Offset
