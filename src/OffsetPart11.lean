import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_228 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (b2_9 : G.blue 2 9) (r0_3 : G.red 0 3) (r0_5 : G.red 0 5) (r2_11 : G.red 2 11) (b4_9 : G.blue 4 9) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 76375658607105 0 2 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
    · rcases e54 G with r7_10|b7_10
      · rcases e6 G with r0_8|b0_8
        · rcases e42 G with r5_6|b5_6
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 57764465345025 0 2 11 10 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 148435768676865 0 2 4 5 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
              · rcases e55 G with r7_11|b7_11
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 70408849601025 0 2 3 11 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 8836732957185 0 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 71023029400065 0 2 3 11 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 75868039361025 0 2 3 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 298084632865 0 1 5 9 8 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 78719855112705 0 2 3 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 111778791097360 1 5 4 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 728117830945 0 1 5 4 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 75868860199425 0 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 93047901882640 1 5 4 10 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_1 G b1_9))
          · rcases e40 G with r4_10|b4_10
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 76454720582145 0 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 78067030045185 0 2 3 11 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · rcases e11 G with r1_3|b1_3
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 95148289569825 0 1 3 2 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 97201820808225 0 1 3 2 11 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 6637738079265 0 1 3 2 4 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 8836633408545 0 1 3 2 4 5 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 111051808442145 0 1 6 7 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 131943813567585 0 5 4 2 3 1 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 113838110495745 0 5 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 131943815788065 0 1 3 5 4 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                          · rcases e2 G with r0_4|b0_4
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 113251998454785 0 5 4 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 57518378808865 0 1 11 10 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                            · exact Or.inr (fast10 444683928865 0 1 5 3 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 186231193569040 1 5 4 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 186325682817040 1 5 4 6 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 169874633811745 0 1 5 4 6 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e19 G with r1_11|b1_11
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 94598667973665 0 1 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 60474760123425 0 1 11 2 3 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 7698285868065 0 1 3 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 7698885522465 0 1 3 2 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 96759446909985 0 1 3 2 11 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                            · rcases e16 G with r1_8|b1_8
                                              · exact Or.inl (fast9 92397633762945 0 5 4 10 11 2 3 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_0 G r0_8))
                                              · exact Or.inr (fast10 141400643687440 1 5 4 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                      · exact Or.inr (fast10 132376321204480 2 3 6 7 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                                    · exact Or.inr (fast10 728117830945 0 1 5 4 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 654885283105 0 1 5 4 2 3 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                            · exact Or.inr (fast10 176576677499920 1 5 4 2 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_1 G b1_11))
                          · exact Or.inr (fast10 169874667365665 0 1 5 4 2 3 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e41 G with r4_11|b4_11
                      · rcases e46 G with r5_10|b5_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 129743791334145 0 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 130038734795265 0 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 128643994486305 0 1 6 7 10 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 78653742723585 0 2 3 11 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 130031487025665 0 2 8 9 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 129756676227585 0 2 8 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 60498919310625 0 1 11 3 2 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 111090405177345 0 5 4 7 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 186368637936400 1 3 2 6 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 130103294632720 1 3 2 8 9 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                              · exact Or.inr (fast10 93013801968400 1 3 2 10 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))
                        · exact Or.inr (fast10 150931184296720 1 3 2 9 8 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_1 G b1_5))
                      · exact Or.inr (fast10 141035580236560 1 3 2 9 8 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                    · exact Or.inr (fast10 169668530025505 0 1 3 2 9 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e10 G with r1_2|b1_2
              · rcases e55 G with r7_11|b7_11
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 95137830028065 0 1 2 3 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 131981744546625 0 3 2 1 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e34 G with r3_10|b3_10
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 163855267283745 0 1 2 3 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 164336186180385 0 1 2 3 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 129232881599265 0 1 2 3 10 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 128670928749345 0 1 2 3 10 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 92865952978960 1 5 4 10 11 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_1 G b1_6))
                                · exact Or.inr (fast10 111531881961505 0 1 5 4 10 11 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 4916028593680 1 5 4 10 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                      · exact Or.inr (fast10 186325684191265 0 1 5 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 93047901882640 1 5 4 10 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_1 G b1_9))
              · rcases e59 G with r9_11|b9_11
                · rcases e51 G with r6_11|b6_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 128133202194945 0 2 3 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 5126167540240 1 2 3 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 132166187549200 1 2 9 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                · rcases e43 G with r5_7|b5_7
                  · rcases e11 G with r1_3|b1_3
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 94559888028705 0 1 3 2 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 151141312233505 0 1 5 6 7 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                    · exact Or.inr (fast10 132376322187280 1 3 6 7 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                  · exact Or.inr (fast10 167814378238480 1 2 3 6 7 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
        · exact Or.inr (fast10 389100631585 0 1 5 4 9 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
      · rcases e41 G with r4_11|b4_11
        · rcases e21 G with r2_5|b2_5
          · rcases e19 G with r1_11|b1_11
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 94590618305025 0 2 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
              · rcases e6 G with r0_8|b0_8
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 95140239901185 0 2 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 61611311396385 0 1 11 4 5 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 88549348492065 0 1 2 3 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 106141531337505 0 1 2 5 4 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113902537212705 0 1 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 8385474103585 0 1 5 4 6 7 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 186326506012705 0 1 5 4 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 4979321025040 1 2 3 10 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                · exact Or.inr (fast10 389100631585 0 1 5 4 9 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 186094610244880 1 5 4 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e9 G with r0_11|b0_11
            · rcases e18 G with r1_10|b1_10
              · rcases e57 G with r8_11|b8_11
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 144396807244065 0 1 10 8 9 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 109433887671585 0 1 10 3 2 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 126813214359585 0 1 10 3 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 126446387741985 0 1 10 3 2 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 127977150493185 0 2 3 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 167814944216080 1 5 4 2 3 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                          · exact Or.inr (fast10 76447794929920 2 3 6 11 10 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 126461027050785 0 1 10 8 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 7324330850320 1 5 4 6 7 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 149161615835920 1 5 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e59 G with r9_11|b9_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 127977150493185 0 2 3 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 11503334037520 1 5 4 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_1 G b1_10))
                  · exact Or.inr (fast10 169906307875600 1 5 2 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 11358445991440 1 5 4 8 9 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_1 G b1_10))
            · exact Or.inr (fast10 186262081503265 0 1 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 76555227466000 1 5 4 11 10 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_1 G b1_9))
  · exact Or.inr (fast10 591182194465 0 1 5 4 6 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))

theorem b910_229 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (b2_9 : G.blue 2 9) (_r0_3 : G.red 0 3) (r0_5 : G.red 0 5) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e31 G with r3_7|b3_7
    · rcases e9 G with r0_11|b0_11
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (fast9 3661291882785 0 1 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 76373118431745 0 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
          · rcases e50 G with r6_10|b6_10
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 75868292002305 0 2 3 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
              · rcases e32 G with r3_8|b3_8
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 3742325836065 0 1 10 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 3879774216225 0 1 10 6 7 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 3330018926625 0 1 10 6 7 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 162209439178785 0 1 10 6 7 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e4 G with r0_6|b0_6
                              · rcases e11 G with r1_3|b1_3
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 5517044232225 0 1 3 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 167126931812385 0 1 3 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 6598236256545 0 1 3 7 6 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 60474592346145 0 1 11 3 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 5052578361345 0 5 4 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 53504678167585 0 1 11 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 186231193569040 1 5 4 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 70740135715600 1 3 2 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 60474592346145 0 1 11 3 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 3299953043745 0 1 10 6 7 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 517983196705 0 1 5 4 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 53358968046625 0 1 11 2 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e5 G with r0_7|b0_7
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 75866412955425 0 1 3 11 10 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 113903656784385 0 2 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 130038859053345 0 1 3 9 8 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 5500079146785 0 1 4 5 10 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                              · rcases e14 G with r1_6|b1_6
                                                · rcases e28 G with r3_4|b3_4
                                                  · exact Or.inl (fast9 129742511814945 0 1 3 4 5 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                                                  · rcases e55 G with r7_11|b7_11
                                                    · exact Or.inl (fast9 131943099282465 0 1 3 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                    · exact Or.inr (fast10 123834798986785 0 1 5 4 3 2 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                                · exact Or.inr (fast10 130430691285025 0 1 6 7 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                                            · exact Or.inr (fast10 186050811470080 2 3 9 6 7 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                                        · exact Or.inr (fast10 106281234072865 0 1 5 4 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 70740135715600 1 3 2 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                                · exact Or.inr (fast10 111603268978465 0 1 5 4 10 11 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 93087093425680 1 5 4 10 11 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 169807524923425 0 1 5 4 6 7 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) b2_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e51 G with r6_11|b6_11
                  · rcases e46 G with r5_10|b5_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 3299954157345 0 1 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 113903690330625 0 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 719561450785 0 1 5 4 2 3 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 169351969994785 0 1 4 6 7 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 186243833340160 2 3 8 7 6 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 106280125695760 1 5 4 7 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
            · rcases e28 G with r3_4|b3_4
              · rcases e5 G with r0_7|b0_7
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 3659318921505 0 1 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 3660932739105 0 1 10 8 9 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 3317419241505 0 1 10 8 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e32 G with r3_8|b3_8
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 3318272643105 0 1 10 8 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 73668974115105 0 1 10 11 6 7 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 3659322124065 0 1 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 167155838825505 0 1 3 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 186051412107520 2 3 9 4 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                                    · exact Or.inr (fast10 130430726805520 1 5 4 7 6 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_1 G b1_9))
                              · exact Or.inr (fast10 76521127551760 1 3 2 11 10 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))
                          · exact Or.inr (fast10 111776593315600 1 5 4 6 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 95286116680720 1 5 4 2 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 132287831475745 0 1 5 4 9 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · rcases e43 G with r5_7|b5_7
                · rcases e16 G with r1_8|b1_8
                  · rcases e4 G with r0_6|b0_6
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 3661197510945 0 1 10 8 9 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 186188849946880 2 3 4 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 517983196705 0 1 5 4 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 113295199782160 1 5 4 3 2 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_1 G b1_8))
                · exact Or.inr (fast10 186325752029440 2 3 4 5 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_2 G b2_11))
      · exact Or.inr (fast10 176503378938145 0 1 5 4 6 7 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_0 G b0_11))
    · rcases e40 G with r4_10|b4_10
      · rcases e57 G with r8_11|b8_11
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 78499127243265 0 2 3 11 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 151321699378960 1 5 4 6 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
        · exact Or.inr (fast10 141464749434640 1 5 4 6 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 93086976013840 1 5 4 10 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 169833008400400 1 5 4 6 7 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_1 G b1_10))

theorem b910_230 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (b2_9 : G.blue 2 9) (r0_3 : G.red 0 3) (b0_5 : G.blue 0 5) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e32 G with r3_8|b3_8
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 144398528581665 0 1 10 8 9 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
      · rcases e28 G with r3_4|b3_4
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 126804715145505 0 1 10 8 9 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e19 G with r1_11|b1_11
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 73668981461025 0 1 10 11 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 3659318921505 0 1 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 59405101992225 0 1 11 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 91276651759905 0 1 10 8 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 94783362629665 0 1 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e4 G with r0_6|b0_6
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 73695347822625 0 1 10 11 3 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 73693208727585 0 1 10 11 3 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 57198378381345 0 1 11 10 8 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 73693133244705 0 1 10 11 6 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 93085772488960 2 3 7 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 129967229304865 0 1 9 8 7 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 167351096246305 0 1 9 8 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
            · rcases e54 G with r7_10|b7_10
              · rcases e27 G with r2_11|b2_11
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 3299699296545 0 1 10 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 3659318921505 0 1 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 144037756799265 0 1 10 4 5 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 109505643835425 0 1 10 7 6 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 126445280335905 0 1 10 4 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 3740921071905 0 1 10 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 148446961289505 0 1 8 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                        · rcases e31 G with r3_7|b3_7
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 131942838389025 0 1 4 3 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                            · rcases e29 G with r3_5|b3_5
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 8797224851745 0 1 6 7 3 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                                · rcases e15 G with r1_7|b1_7
                                                  · exact Or.inl (fast9 148434881693985 0 1 7 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 108882873583905 0 1 10 7 6 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e8 G with r0_10|b0_10
                                                      · rcases e50 G with r6_10|b6_10
                                                        · rcases e11 G with r1_3|b1_3
                                                          · rcases e5 G with r0_7|b0_7
                                                            · exact Or.inl (fast9 129744927731745 0 1 3 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                            · rcases e30 G with r3_6|b3_6
                                                              · rcases e59 G with r9_11|b9_11
                                                                · exact Or.inl (fast9 115965274632225 0 1 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                · rcases e2 G with r0_4|b0_4
                                                                  · exact Or.inl (fast9 96759003558945 0 1 3 2 11 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                                                  · rcases e23 G with r2_7|b2_7
                                                                    · exact Or.inl (fast9 6599340210465 0 1 3 4 5 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                                    · exact Or.inr (fast10 53139359729185 0 1 11 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                              · exact Or.inr (fast10 591183177505 0 1 4 5 6 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 371391542305 0 1 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 149161366454305 0 1 4 5 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 508226148385 0 1 4 6 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                                          · exact Or.inr (fast10 289787176225 0 1 8 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 57545996173345 0 1 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 57589197505825 0 1 11 10 2 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 57902724677665 0 1 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57829430198305 0 1 11 10 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · exact Or.inr (fast10 57655786296865 0 1 11 10 3 2 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 53147949663265 0 1 11 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 57682898255905 0 1 11 10 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e54 G with r7_10|b7_10
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 59405101992225 0 1 11 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e22 G with r2_6|b2_6
              · rcases e58 G with r9_10|b9_10
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 95074520175105 0 2 6 7 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                  · exact Or.inr (fast10 53211434682145 0 1 11 7 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 57545996173345 0 1 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 224792250145 0 1 9 8 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e27 G with r2_11|b2_11
            · rcases e47 G with r5_11|b5_11
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 126804715149345 0 1 10 8 9 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                · rcases e16 G with r1_8|b1_8
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 123433071777825 0 1 8 9 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e9 G with r0_11|b0_11
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 105841001797665 0 1 8 9 5 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 92374411798305 0 1 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 109212545882145 0 1 10 8 9 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 151116817126945 0 1 5 4 3 2 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 186300652344865 0 1 5 4 3 2 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 224792250145 0 1 9 8 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 426370500385 0 1 8 7 6 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 126463567222305 0 1 10 8 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 150841943544865 0 1 9 2 3 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
            · exact Or.inr (fast10 94766182761505 0 1 9 2 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 233952597025 0 1 9 2 3 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · rcases e20 G with r2_4|b2_4
    · rcases e29 G with r3_5|b3_5
      · rcases e54 G with r7_10|b7_10
        · rcases e32 G with r3_8|b3_8
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 3659318925345 0 1 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e40 G with r4_10|b4_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 3742074177825 0 1 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 3299699300385 0 1 10 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57196087372065 0 1 11 10 8 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 3594895517985 0 1 10 9 8 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · exact Or.inr (fast10 57545996173345 0 1 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 132166187548705 0 1 9 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 233952597025 0 1 9 2 3 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 129967197847585 0 1 9 8 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e54 G with r7_10|b7_10
        · rcases e19 G with r1_11|b1_11
          · rcases e6 G with r0_8|b0_8
            · rcases e40 G with r4_10|b4_10
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 3659318925345 0 1 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 3299699300385 0 1 10 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 76456440901665 0 1 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 8836633408545 0 1 3 2 4 5 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 75892079999265 0 1 3 11 10 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 76373108996385 0 1 3 11 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 7187359675425 0 1 3 2 4 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 61061550458145 0 1 11 3 2 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 92398437295905 0 1 7 10 11 3 2 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 95039919265825 0 1 7 6 11 10 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                                      · exact Or.inr (fast10 92601485688865 0 1 9 10 11 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 129948675822625 0 1 9 2 3 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 169531090097185 0 1 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 371391542305 0 1 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 132166187548705 0 1 9 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 251665011745 0 1 9 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 53284784085025 0 1 11 6 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
        · exact Or.inr (fast10 129967197847585 0 1 9 8 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e34 G with r3_10|b3_10
      · rcases e29 G with r3_5|b3_5
        · rcases e19 G with r1_11|b1_11
          · rcases e40 G with r4_10|b4_10
            · rcases e30 G with r3_6|b3_6
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 3661040224545 0 1 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e27 G with r2_11|b2_11
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 3300268476705 0 1 10 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 3740922054945 0 1 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 3659319904545 0 1 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 63187659543585 0 1 11 2 3 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 61125980209185 0 1 11 3 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 62968523415585 0 1 11 9 8 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 62674434020385 0 1 11 2 3 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 148435684899105 0 1 3 5 4 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · rcases e26 G with r2_10|b2_10
                                            · rcases e6 G with r0_8|b0_8
                                              · exact Or.inl (fast9 61611312632865 0 1 11 2 3 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e33 G with r3_9|b3_9
                                                · rcases e48 G with r6_8|b6_8
                                                  · exact Or.inl (fast9 148452944132385 0 1 3 8 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                  · rcases e31 G with r3_7|b3_7
                                                    · rcases e58 G with r9_10|b9_10
                                                      · rcases e44 G with r5_8|b5_8
                                                        · exact Or.inl (fast9 148867865655585 0 1 3 5 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                        · rcases e38 G with r4_8|b4_8
                                                          · exact Or.inl (fast9 9302903699745 0 1 3 5 4 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                                          · rcases e50 G with r6_10|b6_10
                                                            · rcases e16 G with r1_8|b1_8
                                                              · exact Or.inl (fast9 148446960306465 0 1 8 3 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                              · rcases e46 G with r5_10|b5_10
                                                                · rcases e28 G with r3_4|b3_4
                                                                  · rcases e12 G with r1_4|b1_4
                                                                    · exact Or.inl (fast9 148435764463905 0 1 4 3 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                                    · rcases e2 G with r0_4|b0_4
                                                                      · exact Or.inl (fast9 61574631478305 0 1 11 2 3 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                                                      · rcases e23 G with r2_7|b2_7
                                                                        · exact Or.inl (fast9 6599340210465 0 1 3 4 5 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                                        · exact Or.inr (fast10 141400644781345 0 1 5 4 2 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                                                  · exact Or.inr (fast10 526539576865 0 1 5 4 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 93086809587745 0 1 5 10 11 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 149096940961825 0 1 5 4 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 132604266545185 0 1 5 4 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 526539580705 0 1 5 4 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                                            · exact Or.inr (fast10 130432120390945 0 1 5 4 2 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 728121029665 0 1 3 2 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 113977781911585 0 1 5 4 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 169739124213025 0 1 5 4 2 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 233952597025 0 1 9 2 3 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 123370094528545 0 1 9 8 7 6 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 224792246305 0 1 9 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 132166187548705 0 1 9 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 53284784637985 0 1 11 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 224792123425 0 1 9 8 7 6 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
      · exact Or.inr (fast10 129948675822625 0 1 9 2 3 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_231 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b1_5 : G.blue 1 5) (b7_8 : G.blue 7 8) (b2_9 : G.blue 2 9) (r0_3 : G.red 0 3) (b0_5 : G.blue 0 5) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e34 G with r3_10|b3_10
    · rcases e59 G with r9_11|b9_11
      · rcases e55 G with r7_11|b7_11
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 97200528986145 0 1 6 7 11 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
          · rcases e28 G with r3_4|b3_4
            · rcases e26 G with r2_10|b2_10
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 73668729803265 0 2 10 11 7 6 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 78435498104865 0 1 7 11 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 88250421119265 0 1 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 131943090047265 0 1 4 3 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 113903941988865 0 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e47 G with r5_11|b5_11
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 57610409644545 0 2 11 10 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 80781187948800 2 3 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 73669298000385 0 2 10 11 5 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e9 G with r0_11|b0_11
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 164334039217185 0 1 3 2 10 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 164334047081505 0 1 3 2 10 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 115964122509345 0 1 3 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                · rcases e57 G with r8_11|b8_11
                                                  · rcases e51 G with r6_11|b6_11
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 140739221928225 0 1 3 4 5 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                      · rcases e19 G with r1_11|b1_11
                                                        · rcases e5 G with r0_7|b0_7
                                                          · exact Or.inl (fast9 146744268567585 0 1 3 2 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                          · rcases e32 G with r3_8|b3_8
                                                            · rcases e44 G with r5_8|b5_8
                                                              · exact Or.inl (fast9 163853010220065 0 1 3 2 10 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                              · rcases e31 G with r3_7|b3_7
                                                                · rcases e33 G with r3_9|b3_9
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · exact Or.inl (fast9 146741853238305 0 1 3 2 10 8 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                                                    · rcases e4 G with r0_6|b0_6
                                                                      · exact Or.inl (fast9 146742003643425 0 1 3 2 10 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                                                      · rcases e38 G with r4_8|b4_8
                                                                        · exact Or.inl (fast9 163853011203105 0 1 3 2 10 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                        · rcases e48 G with r6_8|b6_8
                                                                          · exact Or.inl (fast9 163855267279905 0 1 3 2 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                          · rcases e40 G with r4_10|b4_10
                                                                            · exact Or.inl (fast9 165506569285665 0 1 3 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                            · rcases e21 G with r2_5|b2_5
                                                                              · exact Or.inl (fast9 105554534414625 0 1 3 6 7 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                                                              · exact Or.inr (fast10 11430041028385 0 1 6 7 8 9 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                                                                  · rcases e20 G with r2_4|b2_4
                                                                    · exact Or.inl (fast9 105554533431585 0 1 3 6 7 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                                                    · exact Or.inr (fast10 445225587745 0 1 4 2 3 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 589830514465 0 1 4 6 7 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 718958463265 0 1 4 5 6 7 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 169833008398465 0 5 4 6 7 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 169696175521825 0 1 4 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 186325682815105 0 5 4 6 7 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 371391542305 0 1 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 74395399094305 0 1 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 74395400077345 0 1 10 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 127977149510145 0 2 3 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 169686415210000 1 6 7 8 9 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 444683928865 0 1 5 3 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 361727882785 0 1 7 8 9 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 3669926413345 0 1 10 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 434926880545 0 1 6 7 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e29 G with r3_5|b3_5
          · rcases e20 G with r2_4|b2_4
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 88248701916705 0 1 8 9 11 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_2 G r2_11) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 113902537101825 0 2 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 113976958713985 0 5 4 6 7 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 74175438456865 0 1 10 11 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 74175437903905 0 1 10 11 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
      · exact Or.inr (fast10 74038670589985 0 1 10 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 11503334037520 1 5 4 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_1 G b1_10))
  · exact Or.inr (fast10 169833008400400 1 5 4 6 7 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_1 G b1_10))

theorem b910_232 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (r1_6 : G.red 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · exact Or.inl (fast9 6005498314785 0 1 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 5524461487905 0 1 6 7 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
    · rcases e5 G with r0_7|b0_7
      · rcases e28 G with r3_4|b3_4
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 296413066785 0 1 6 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
          · rcases e8 G with r0_10|b0_10
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 111567194556705 0 1 6 7 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 10404560585985 0 5 4 3 2 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                · rcases e18 G with r1_10|b1_10
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 9930019268385 0 1 6 5 4 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 3659318921505 0 1 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 22608901665 0 1 6 7 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 5498692204065 0 1 6 7 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 169906309177600 2 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 9897335014785 0 5 4 3 2 7 6 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 176130004129825 0 1 9 4 5 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 22608901665 0 1 6 7 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 169476279926800 1 9 8 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_1 G b1_10))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 28322252145 0 5 4 3 2 8 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_1 G r1_8) r1_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 169612645138465 0 1 8 9 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 111567194556705 0 1 6 7 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e52 G with r7_8|b7_8
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 129764980949025 0 1 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e23 G with r2_7|b2_7
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 148460973065505 0 1 6 7 2 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 7723485234465 0 1 6 7 2 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 6005488388385 0 1 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 7178023863585 0 1 6 7 2 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 6628268573985 0 1 6 7 2 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 6619678639905 0 1 6 7 8 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 94589188872225 0 1 6 7 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 94589198272545 0 1 6 7 11 10 8 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_5 (r5_0 G r0_5))
                                    · exact Or.inr (fast10 129965719136545 0 1 9 8 4 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 167157526700865 0 3 2 1 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 167424049546785 0 1 6 9 8 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 130431869858320 1 2 3 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_1 G b1_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 6005488392225 0 1 6 7 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 176130575782945 0 1 9 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 132240214328865 0 1 6 9 8 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 140945631062305 0 1 9 5 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 113457275379745 0 1 9 6 7 11 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 105761293510945 0 1 9 4 5 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 167156956288545 0 1 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e2 G with r0_4|b0_4
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 7732074669345 0 1 6 7 2 3 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 31516603425 0 1 3 2 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e53 G with r7_9|b7_9
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 370501224225 0 1 6 7 9 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 31734711585 0 1 6 3 2 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e13 G with r1_5|b1_5
                                                · exact Or.inl (fast9 289214628465 0 2 8 9 7 6 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 167814373795600 1 5 4 6 7 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                                            · exact Or.inr (fast10 129948707276065 0 1 9 3 2 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                                        · exact Or.inr (fast10 93048728396560 1 3 2 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_1 G b1_9))
                                  · exact Or.inr (fast10 169759463645440 2 3 7 6 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                                · exact Or.inr (fast10 76074759910945 0 1 9 11 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 169905490305280 2 3 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 31198828065 0 1 6 7 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 186025318316065 0 1 9 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186040810043425 0 1 9 8 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e9 G with r0_11|b0_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 6005488388385 0 1 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 167153466623265 0 1 6 3 2 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 5524461979425 0 1 6 7 10 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 8818701399585 0 1 6 7 8 2 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 167144393408625 0 4 5 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 76074759907105 0 1 9 11 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 167144390144625 0 2 3 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 94848606019840 2 3 8 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 5941063882785 0 1 6 7 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 225608902945 0 1 9 8 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 130105988358400 2 3 5 8 9 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 167488526680065 0 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 169476809328400 1 9 8 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 169463361594640 1 9 6 7 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e34 G with r3_10|b3_10
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 4428171597345 0 1 6 10 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 186025637074465 0 1 9 4 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186025318319905 0 1 9 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176147178821665 0 1 9 8 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
            · rcases e9 G with r0_11|b0_11
              · rcases e26 G with r2_10|b2_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 167156419417665 0 7 6 1 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 9166593722145 0 1 6 7 9 8 2 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 167422177838625 0 1 6 9 8 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) r2_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 6078512236065 0 1 6 7 10 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 5524460996385 0 1 6 7 10 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 150634825581345 0 1 2 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 5528756946465 0 1 6 7 10 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 165289534685985 0 1 2 8 9 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 76310983094305 0 1 3 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 444686025505 0 1 2 3 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 70950269366305 0 1 3 11 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 169906306035745 0 1 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 57683960923425 0 1 11 10 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 95211422222145 0 7 6 1 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 728120046625 0 1 3 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 169874669581345 0 1 3 2 5 4 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 176576679715600 1 3 2 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_1 G b1_11))
                    · exact Or.inr (fast10 57902724685840 1 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 169906309177600 2 3 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
              · exact Or.inr (fast10 176146650468385 0 1 9 8 7 6 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_0 G b0_11))
      · rcases e57 G with r8_11|b8_11
        · rcases e58 G with r9_10|b9_10
          · rcases e50 G with r6_10|b6_10
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 5941073805345 0 1 6 7 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 5524461979425 0 1 6 7 10 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e51 G with r6_11|b6_11
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 5787310621185 0 2 8 9 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 4419581670945 0 1 6 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 91278624721185 0 1 10 8 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 3334061713185 0 1 10 7 6 3 2 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 5941073283105 0 1 6 7 10 9 8 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 226180302625 0 1 9 8 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 226179442465 0 1 9 8 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 130121453275425 0 1 6 7 9 10 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_0 G r0_2))
                        · exact Or.inr (fast10 74322798925345 0 1 10 11 3 2 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                  · exact Or.inr (fast10 140963662362145 0 1 9 8 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 132150394642465 0 1 9 4 5 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 92567978401825 0 1 9 10 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 88187111759905 0 1 9 8 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_233 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (b1_6 : G.blue 1 6) (r4_11 : G.red 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · exact Or.inl (fast9 129743791337985 0 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
  · rcases e53 G with r7_9|b7_9
    · exact Or.inl (fast9 130031487025665 0 2 8 9 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
    · rcases e21 G with r2_5|b2_5
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (fast9 76456443183360 2 5 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8))
        · rcases e44 G with r5_8|b5_8
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 92394149513505 0 1 7 10 11 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 113264885563905 0 2 8 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
              · rcases e8 G with r0_10|b0_10
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 150929452511745 0 2 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 150654574605345 0 1 3 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 129756676227585 0 2 8 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 94560016664865 0 1 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 150650276504865 0 1 5 8 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 74182681757985 0 1 10 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 151066888307745 0 1 5 2 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 132231579697665 0 2 8 9 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 74322915907105 0 1 10 11 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 74219624230945 0 1 10 11 5 4 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 95073399474465 0 1 5 4 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e9 G with r0_11|b0_11
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 167568153576225 0 1 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 113902537212705 0 1 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 167155838829345 0 1 2 3 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e6 G with r0_8|b0_8
                                                · exact Or.inl (fast9 111090411701025 0 1 2 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                · exact Or.inr (fast10 132603693064225 0 1 7 6 4 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 186368386281505 0 1 3 7 6 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 95039213093665 0 1 2 3 11 10 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 113839081280545 0 1 7 2 3 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                · exact Or.inr (fast10 76418649567265 0 1 3 11 10 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e58 G with r9_10|b9_10
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 63251988874785 0 1 11 4 5 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 95074277917185 0 2 7 6 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 8285869965825 0 2 7 6 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 95073405776385 0 2 3 4 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                          · rcases e26 G with r2_10|b2_10
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 76456325744385 0 5 4 11 10 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 111090210374145 0 2 7 6 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                · exact Or.inr (fast10 186231797531920 1 5 4 3 2 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                                            · exact Or.inr (fast10 130432119293200 1 5 4 3 2 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_1 G b1_9))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 95073405776385 0 2 3 4 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 106216809582625 0 1 5 4 3 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 92874382651905 0 2 3 10 11 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 57765062006305 0 1 11 10 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 176220195231760 1 5 4 9 8 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_1 G b1_11))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 113284067181345 0 1 2 3 4 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 76280643531280 1 2 3 11 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                                · exact Or.inr (fast10 113802040594465 0 1 5 4 3 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 111603017347105 0 1 5 4 10 11 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 150920862565665 0 1 8 9 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 113456032863265 0 1 9 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 113537637240865 0 1 8 9 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e25 G with r2_9|b2_9
                  · rcases e29 G with r3_5|b3_5
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 129756676227585 0 2 8 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 75867922597665 0 1 4 11 10 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 74320657608960 2 7 10 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 169768581824545 0 1 4 6 7 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169687228909345 0 1 6 8 9 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169532114501665 0 1 9 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 75892081788705 0 1 4 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
                      · exact Or.inr (fast10 169532114501665 0 1 9 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169738517055265 0 1 4 6 7 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e18 G with r1_10|b1_10
            · rcases e1 G with r0_3|b0_3
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 3659319908385 0 1 10 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                · rcases e23 G with r2_7|b2_7
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 129764729291265 0 2 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 3659318925345 0 1 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 3659322124065 0 1 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 3299699300385 0 1 10 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 129764662182945 0 1 7 2 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 74320120710945 0 1 10 11 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 91261445117985 0 1 10 4 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 91701847037985 0 1 10 4 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e10 G with r1_2|b1_2
                                          · rcases e28 G with r3_4|b3_4
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 113251996484385 0 1 2 3 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e19 G with r1_11|b1_11
                                                · exact Or.inl (fast9 57175956813345 0 1 11 10 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                · rcases e25 G with r2_9|b2_9
                                                  · exact Or.inl (fast9 130038725382945 0 1 2 9 8 10 11 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 53219116533025 0 1 11 3 2 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
                                            · exact Or.inr (fast10 88687660982305 0 1 7 6 11 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 88686889222945 0 1 2 3 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 95283908657185 0 1 6 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 169831652687905 0 1 6 4 5 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e5 G with r0_7|b0_7
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 113252252328705 0 3 2 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 74393170957840 1 6 10 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 655577466145 0 1 6 3 2 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                        · exact Or.inr (fast10 169669512562465 0 1 6 7 9 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 130103159300865 0 3 2 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 57546815054080 2 3 11 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
              · rcases e23 G with r2_7|b2_7
                · rcases e58 G with r9_10|b9_10
                  · rcases e20 G with r2_4|b2_4
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 3325472278305 0 1 10 7 6 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 73669584160545 0 1 10 11 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 3596910331425 0 1 10 9 8 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 108852817627425 0 1 10 7 6 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 76308693583905 0 1 4 11 10 9 8 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 158765483794465 0 1 4 5 8 9 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_0 G b0_3))
                            · exact Or.inr (fast10 167422177288225 0 1 6 9 8 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · exact Or.inr (fast10 370499168545 0 1 6 7 9 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 167632629440545 0 1 6 4 5 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                · exact Or.inr (fast10 509009504545 0 1 6 4 5 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
            · rcases e7 G with r0_9|b0_9
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 76520750253825 0 5 4 11 10 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e12 G with r1_4|b1_4
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 113902537220865 0 3 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 509009504545 0 1 6 4 5 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 169687181854480 1 4 5 8 9 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 74393238065185 0 1 10 11 3 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e18 G with r1_10|b1_10
        · rcases e38 G with r4_8|b4_8
          · rcases e9 G with r0_11|b0_11
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 3742084104225 0 1 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 3329683379745 0 1 10 7 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e57 G with r8_11|b8_11
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 161645397042465 0 1 10 8 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 3334059002145 0 1 10 7 6 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 3603487544865 0 1 10 9 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 3594897618465 0 1 10 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 129763856888865 0 1 3 2 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 3329767245345 0 1 10 7 6 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e52 G with r7_8|b7_8
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 108882883510305 0 1 10 7 6 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 129760904098305 0 2 3 8 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e19 G with r1_11|b1_11
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 59889029482785 0 1 11 4 5 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 60909229965345 0 1 11 4 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 167349280855585 0 1 9 8 3 2 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 126471026245665 0 1 10 6 7 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 r8_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 185967929935120 1 9 8 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                                          · exact Or.inr (fast10 130432121512720 1 3 2 5 4 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_1 G b1_9))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 130103159300865 0 3 2 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 224790161185 0 1 9 8 7 6 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                              · exact Or.inr (fast10 169531022870305 0 1 9 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 167144927200545 0 1 4 8 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 111083039948865 0 5 4 1 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 92565311940385 0 1 9 10 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                              · exact Or.inr (fast10 57545996181760 2 3 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                          · exact Or.inr (fast10 113802040464400 1 4 5 2 3 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e12 G with r1_4|b1_4
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 8065953007905 0 1 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 76519137568545 0 1 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 141463393695265 0 1 6 4 5 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 106135523841040 1 4 5 2 3 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 149159957194000 1 6 4 5 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 176129184274465 0 1 9 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
          · rcases e1 G with r0_3|b0_3
            · rcases e5 G with r0_7|b0_7
              · rcases e50 G with r6_10|b6_10
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 74109661059105 0 1 10 11 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 3742074181665 0 1 10 7 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 74182681757985 0 1 10 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 59404850337825 0 1 11 7 6 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 71095440397840 1 6 7 11 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 176219059820560 1 6 7 9 8 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_1 G b1_11))
                · exact Or.inr (fast10 74393169974800 1 6 10 11 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 655576483105 0 1 6 3 2 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
            · exact Or.inr (fast10 370500151585 0 1 6 7 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 169463108699920 1 9 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))

theorem b910_234 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (_b1_6 : G.blue 1 6) (b4_11 : G.blue 4 11) (r2_7 : G.red 2 7) (r4_9 : G.red 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e42 G with r5_6|b5_6
    · exact Or.inl (fast9 57198102185505 0 1 11 10 8 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 57657093783585 0 1 11 10 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 57175956813345 0 1 11 10 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 57682762924065 0 1 11 10 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 6005447983905 0 1 2 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (fast10 71096865206800 1 2 3 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
  · rcases e31 G with r3_7|b3_7
    · exact Or.inl (fast9 6005447995905 0 2 3 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
    · rcases e8 G with r0_10|b0_10
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 10411878777345 0 2 7 6 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 10194107197185 0 5 4 9 8 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167424001508865 0 5 4 9 8 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 176146935795745 0 1 9 8 3 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
      · rcases e32 G with r3_8|b3_8
        · rcases e45 G with r5_9|b5_9
          · rcases e38 G with r4_8|b4_8
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3329683383585 0 1 10 7 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167144828655105 0 5 4 8 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 132231580688640 2 3 8 9 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 507621430305 0 1 7 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 3806508614145 0 2 10 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 6005498315265 0 2 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 169325705512225 0 1 7 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 179222133363745 0 1 10 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 169550109048865 0 1 9 8 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169532933373985 0 1 9 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169549857574945 0 1 9 8 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_235 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (b1_6 : G.blue 1 6) (b4_11 : G.blue 4 11) (r2_7 : G.red 2 7) (b4_9 : G.blue 4 9) (r0_10 : G.red 0 10) (r5_6 : G.red 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 9931663279905 0 1 4 5 6 7 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) r2_8 r8_10 (r10_0 G r0_10))
  · rcases e33 G with r3_9|b3_9
    · exact Or.inl (fast9 6895445225985 0 2 3 9 8 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
    · rcases e59 G with r9_11|b9_11
      · exact Or.inl (fast9 94847785501185 0 2 8 9 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
      · rcases e6 G with r0_8|b0_8
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 8836732957185 0 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e21 G with r2_5|b2_5
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57214709532705 0 1 11 10 7 6 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) r2_8 (r8_0 G r0_8))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 8836732695585 0 1 3 2 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e27 G with r2_11|b2_11
                  · rcases e52 G with r7_8|b7_8
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 57197816513025 0 2 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 57610419044865 0 2 11 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 150655694038785 0 5 6 7 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3339460822305 0 1 10 3 2 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 74176384356385 0 1 10 11 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (fast10 167496259366945 0 1 6 7 9 8 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e46 G with r5_10|b5_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 6087700914945 0 3 2 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 5516475048705 0 3 2 8 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 8286690616065 0 3 2 5 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 76310983094305 0 1 3 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 111568658571280 1 3 4 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 8285869965825 0 2 7 6 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 167633983086625 0 1 4 6 7 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                        · exact Or.inr (fast10 167560683692065 0 1 6 7 8 9 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e58 G with r9_10|b9_10
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 6959869735425 0 2 3 8 9 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 113839520612865 0 2 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 5787057979905 0 2 8 9 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 88614890010145 0 1 6 7 11 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                      · rcases e31 G with r3_7|b3_7
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 9931128779265 0 2 3 7 6 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e1 G with r0_3|b0_3
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 150634290819585 0 2 3 7 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 131981130412545 0 2 3 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 10412615869185 0 3 2 5 4 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 70951154098960 1 3 2 11 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 88406147740705 0 1 3 2 11 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 148867912083745 0 1 6 4 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 76311268172560 1 3 2 11 10 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_1 G b1_6))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e2 G with r0_4|b0_4
                            · rcases e16 G with r1_8|b1_8
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 6611977393185 0 1 8 2 3 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 9910758696225 0 1 8 5 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167140637279265 0 1 8 2 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 9910760785185 0 1 8 3 2 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 186398695186465 0 1 4 6 7 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 111328139314960 1 4 5 9 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                              · exact Or.inr (fast10 132603944523280 1 4 6 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 132560995374625 0 1 6 7 3 2 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_0 G b0_4))
                          · exact Or.inr (fast10 76308860707600 1 3 2 11 10 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_1 G b1_6))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167135521735425 0 8 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_2 G r2_8) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 176430076102945 0 1 4 6 7 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 76594417115920 1 3 2 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
            · rcases e55 G with r7_11|b7_11
              · rcases e18 G with r1_10|b1_10
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 3334059002145 0 1 10 7 6 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 3317737481505 0 1 10 8 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 3596910331425 0 1 10 9 8 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · exact Or.inr (fast10 151321133401360 1 6 7 3 2 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                · rcases e53 G with r7_9|b7_9
                  · rcases e31 G with r3_7|b3_7
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 10412699615745 0 2 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 8835912118785 0 2 3 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 111069876990465 0 2 3 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                          · exact Or.inr (fast10 169904649233680 1 6 4 5 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 169875392120080 1 6 7 3 2 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 169600515331600 1 6 7 9 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
              · rcases e34 G with r3_10|b3_10
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 6611977393185 0 1 8 2 3 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                  · exact Or.inr (fast10 71031015888400 1 6 7 11 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 76554344949520 1 6 7 11 10 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_1 G b1_9))
        · rcases e31 G with r3_7|b3_7
          · rcases e55 G with r7_11|b7_11
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 10412164657665 0 2 3 7 6 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3317737481505 0 1 10 8 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                · rcases e20 G with r2_4|b2_4
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 150635075032065 0 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 74328813555745 0 1 10 11 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 74328712893985 0 1 10 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e20 G with r2_4|b2_4
              · rcases e10 G with r1_2|b1_2
                · rcases e29 G with r3_5|b3_5
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 10411106648865 0 1 2 3 5 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57175956809505 0 1 11 10 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 6895445213985 0 1 2 9 8 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                        · exact Or.inr (fast10 106215950743585 0 1 4 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 88623487148065 0 1 6 7 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 88624083780385 0 1 2 3 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 88623479809825 0 1 6 7 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e45 G with r5_9|b5_9
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3815094880545 0 1 10 7 6 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · exact Or.inr (fast10 74330432622625 0 1 10 11 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 106215674171425 0 1 6 7 3 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_236 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (b1_6 : G.blue 1 6) (b4_11 : G.blue 4 11) (r2_7 : G.red 2 7) (b4_9 : G.blue 4 9) (r0_10 : G.red 0 10) (b5_6 : G.blue 5 6) (r3_8 : G.red 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · rcases e59 G with r9_11|b9_11
    · exact Or.inl (fast9 94847651807745 0 2 8 9 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 6620433629985 0 1 2 3 8 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
      · rcases e34 G with r3_10|b3_10
        · rcases e52 G with r7_8|b7_8
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57176493676065 0 1 11 10 3 2 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 6959736041985 0 2 3 8 9 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
              · rcases e44 G with r5_8|b5_8
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 92360966418945 0 2 3 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 9922185299745 0 1 7 4 5 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 76281463386640 1 2 3 11 10 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 76308860711440 1 2 3 11 10 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_1 G b1_6))
          · exact Or.inr (fast10 71096865206800 1 2 3 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 94577068880385 0 2 3 8 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 92865960620560 1 2 3 10 11 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_1 G b1_6))
  · rcases e25 G with r2_9|b2_9
    · rcases e19 G with r1_11|b1_11
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 62707931837985 0 1 11 6 7 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 57691342935585 0 1 11 10 7 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 57210316027425 0 1 11 10 7 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
            · exact Or.inr (fast10 158555031642145 0 1 9 8 5 4 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_0 G b0_3))
      · rcases e21 G with r2_5|b2_5
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 10331663385345 0 5 2 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
          · rcases e10 G with r1_2|b1_2
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 10194222342945 0 1 2 9 8 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
              · rcases e44 G with r5_8|b5_8
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 113285224465185 0 1 2 7 6 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 9919231387425 0 1 4 5 8 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 111567153660705 0 1 2 7 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 7724655182625 0 1 2 4 5 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 148457164653345 0 1 2 3 8 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167153421779745 0 1 2 4 5 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 9910758999585 0 1 8 5 4 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 10340136080385 0 5 4 2 3 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 176211612946465 0 1 8 9 3 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_0 G b0_11))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 10340136080385 0 5 4 2 3 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 3321093449505 0 1 10 7 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 74148488841505 0 1 10 11 5 4 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e46 G with r5_10|b5_10
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 9926550250785 0 1 7 6 2 3 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 7112471384865 0 1 2 4 5 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 130104132370465 0 1 7 8 9 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 158911193915425 0 1 4 5 6 7 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_0 G b0_3))
                                · exact Or.inr (fast10 111568658563105 0 1 4 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 3951374464545 0 1 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 74038703030305 0 1 10 11 9 8 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 71096858793505 0 1 4 11 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 111568658563105 0 1 4 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e57 G with r8_11|b8_11
                            · rcases e5 G with r0_7|b0_7
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 8828580348705 0 1 2 3 4 5 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 8819990545185 0 1 2 3 8 5 4 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 113273470993185 0 1 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 113273329435425 0 1 2 3 8 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 70577495168545 0 1 9 11 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 70577746826785 0 1 9 11 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 7995232641825 0 1 2 9 8 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 149159956210960 1 6 5 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 88184446281505 0 1 9 8 11 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 141398968202785 0 1 6 5 4 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · rcases e9 G with r0_11|b0_11
                  · rcases e22 G with r2_6|b2_6
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 6628553786145 0 1 2 6 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 167278071006465 0 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 53504110968865 0 1 11 3 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 176073916913680 1 9 8 5 4 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_1 G b1_11))
                  · exact Or.inr (fast10 176147217682465 0 1 9 8 5 4 7 6 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_0 G b0_11))
            · rcases e57 G with r8_11|b8_11
              · rcases e46 G with r5_10|b5_10
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 113273473090305 0 5 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_2 G r2_5) (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 9927821321505 0 1 4 5 2 3 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 131967979901985 0 1 7 2 3 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 150664770700545 0 5 4 3 2 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 8827610084385 0 1 3 2 7 6 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 7715465736705 0 2 3 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 9909907253025 0 1 8 6 7 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_10 (r10_0 G r0_10))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 132366606550305 0 1 8 3 2 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 167814126580240 1 2 3 7 6 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                                        · exact Or.inr (fast10 95211003265825 0 1 2 3 11 10 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 76527869243920 1 2 3 11 10 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_1 G b1_8))
                                · exact Or.inr (fast10 95039214076705 0 1 2 3 11 10 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 5052226041345 0 5 4 10 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 88686921663265 0 1 2 3 11 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 95146578756385 0 1 2 3 11 10 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · exact Or.inr (fast10 88478910399265 0 1 2 3 11 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 76555802325520 1 2 3 11 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_1 G b1_9))
              · rcases e4 G with r0_6|b0_6
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 8068249170945 0 5 3 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 176512003551760 1 2 3 5 4 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_1 G b1_11))
                · exact Or.inr (fast10 88467914113825 0 1 2 3 11 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))
        · rcases e48 G with r6_8|b6_8
          · rcases e57 G with r8_11|b8_11
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 9931694753025 0 5 4 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 7715465736705 0 2 3 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · rcases e1 G with r0_3|b0_3
                  · rcases e58 G with r9_10|b9_10
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 10467707741985 0 1 7 6 8 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_10 (r10_0 G r0_10))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167633731199745 0 3 2 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 185818343306785 0 1 7 6 5 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 151321132168720 1 6 7 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                  · exact Or.inr (fast10 57176341457185 0 1 11 10 4 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 141464182224400 1 6 7 4 5 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 176073601357840 1 9 8 6 7 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_1 G b1_11))
    · rcases e40 G with r4_10|b4_10
      · rcases e5 G with r0_7|b0_7
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 9159292957185 0 2 3 8 9 5 4 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_0 G r0_7))
          · rcases e18 G with r1_10|b1_10
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 3742074177825 0 1 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 74039062198305 0 1 10 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 3326726141985 0 1 10 4 5 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 4421822146305 0 5 4 10 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 92361394976865 0 5 4 10 11 1 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11) r1_3 (r3_2 G) r2_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 371958756385 0 1 3 2 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 53191466566945 0 1 11 3 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 169737951938320 1 6 7 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 105762118915105 0 1 9 2 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e4 G with r0_6|b0_6
        · rcases e44 G with r5_8|b5_8
          · rcases e16 G with r1_8|b1_8
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 15187928865 0 1 8 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e9 G with r0_11|b0_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167152383448065 0 6 7 2 3 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 130430411245840 1 6 7 4 5 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_1 G b1_9))
                · rcases e31 G with r3_7|b3_7
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 148448574723105 0 1 8 2 3 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 94847910312225 0 1 8 9 11 10 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57202672949025 0 1 11 10 3 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 75881344165665 0 1 8 11 10 3 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
                              · exact Or.inr (fast10 176510325843745 0 1 6 5 4 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176541465475105 0 1 6 7 5 4 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186229836842785 0 1 6 5 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186299626051105 0 1 6 7 3 2 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 111712136362000 1 6 5 4 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 57902190895360 2 3 11 10 4 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_2 G b2_9))
        · exact Or.inr (fast10 113456033846305 0 1 9 2 3 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))

theorem b910_237 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (b1_6 : G.blue 1 6) (b4_11 : G.blue 4 11) (r2_7 : G.red 2 7) (b4_9 : G.blue 4 9) (r0_10 : G.red 0 10) (b5_6 : G.blue 5 6) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e9 G with r0_11|b0_11
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 4420336645665 0 1 7 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
      · rcases e49 G with r6_9|b6_9
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 167496007026465 0 1 7 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
          · exact Or.inr (fast10 95283886458640 1 6 5 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
        · rcases e46 G with r5_10|b5_10
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 9239289418785 0 1 7 2 3 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
            · rcases e43 G with r5_7|b5_7
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 8827039667745 0 1 7 6 3 2 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 167148055299105 0 1 7 2 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 167560371766305 0 1 7 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 132376001774625 0 1 7 2 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 3742262925345 0 1 10 5 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e10 G with r1_2|b1_2
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 7723517805345 0 1 2 7 6 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 113250864268065 0 1 2 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 57197967509025 0 1 11 10 8 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 167156642022945 0 1 7 5 4 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e5 G with r0_7|b0_7
                                            · rcases e7 G with r0_9|b0_9
                                              · rcases e34 G with r3_10|b3_10
                                                · exact Or.inl (fast9 6151202694945 0 1 7 5 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 186093187532560 1 6 7 9 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                              · exact Or.inr (fast10 53466310788385 0 1 11 3 2 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                            · exact Or.inr (fast10 655574267425 0 1 6 5 4 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 186186870257680 1 6 4 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 8131187377185 0 1 7 2 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 130103327076880 1 2 3 8 9 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_1 G b1_6))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 6627944405025 0 1 7 5 4 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 151003584950305 0 1 6 7 9 8 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                · exact Or.inr (fast10 130292188333345 0 1 6 3 2 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e22 G with r2_6|b2_6
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 8350832009985 0 3 2 6 7 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 74393237082145 0 1 10 11 3 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 169758623810320 1 6 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 105779298783265 0 1 9 8 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 8131188360225 0 1 7 2 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57546128754465 0 1 11 10 9 8 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
                          · exact Or.inr (fast10 57763139264545 0 1 11 10 4 5 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                      · exact Or.inr (fast10 167632628457505 0 1 6 5 4 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
              · rcases e7 G with r0_9|b0_9
                · rcases e27 G with r2_11|b2_11
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 8827039667745 0 1 7 6 3 2 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 111704348297025 0 6 7 1 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 169768015724560 1 6 7 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 105779047125025 0 1 9 8 3 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 106279809156880 1 6 7 5 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 123872281526305 0 1 6 7 5 4 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e37 G with r4_7|b4_7
            · rcases e27 G with r2_11|b2_11
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 95138635318305 0 1 7 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 113903608726785 0 5 4 7 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 130468277420065 0 1 6 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 111776561858320 1 6 4 5 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 130469065949200 1 6 7 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_1 G b1_9))
    · rcases e22 G with r2_6|b2_6
      · rcases e27 G with r2_11|b2_11
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 95138635318305 0 1 7 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
          · rcases e31 G with r3_7|b3_7
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 7723166483745 0 1 7 3 2 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e43 G with r5_7|b5_7
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 94588880028705 0 1 7 2 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 9930774243105 0 1 7 5 4 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 76375265379105 0 1 2 11 10 8 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_0 G r0_5))
                          · exact Or.inr (fast10 186251264672545 0 1 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186187956908065 0 1 6 7 9 8 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176428721477665 0 1 6 5 4 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176438386266145 0 1 6 7 5 4 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176429799657505 0 1 6 7 3 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 176364296964385 0 1 6 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 176145325184545 0 1 9 8 3 2 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
  · rcases e40 G with r4_10|b4_10
    · rcases e7 G with r0_9|b0_9
      · rcases e27 G with r2_11|b2_11
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 8066830959105 0 2 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
          · rcases e18 G with r1_10|b1_10
            · rcases e9 G with r0_11|b0_11
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 3952527566625 0 1 10 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 3951375443745 0 1 10 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 5052578334465 0 5 4 10 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 93085421174800 1 7 6 10 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 176438134607905 0 1 7 6 5 4 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 169767764066320 1 7 6 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 106279557498640 1 7 6 5 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 123872029868065 0 1 7 6 5 4 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 130468813307920 1 7 6 5 4 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_1 G b1_9))

theorem b910_238 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (b1_6 : G.blue 1 6) (b4_11 : G.blue 4 11) (r2_7 : G.red 2 7) (b4_9 : G.blue 4 9) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e32 G with r3_8|b3_8
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 57198236428065 0 1 11 10 8 3 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
      · rcases e25 G with r2_9|b2_9
        · rcases e44 G with r5_8|b5_8
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 111070128648705 0 2 3 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 6628481141025 0 1 4 5 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e31 G with r3_7|b3_7
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167568956474625 0 5 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3815014159905 0 1 10 7 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 7732645082145 0 1 3 2 6 7 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 148448574723105 0 1 8 2 3 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 148804520129025 0 2 3 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 76520751264000 2 4 5 11 10 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9))
                                · exact Or.inr (fast10 169739121144865 0 1 3 2 4 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 111567153672705 0 2 3 7 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 434606982945 0 1 7 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 590107341825 0 5 4 2 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 169540990730305 0 8 9 1 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 6620567323425 0 1 2 3 8 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 169806705098785 0 1 7 6 5 4 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e57 G with r8_11|b8_11
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 94577202573825 0 2 3 8 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 169668530029345 0 1 2 3 9 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 105852312236560 1 2 3 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                                        · exact Or.inr (fast10 176293241504545 0 1 2 3 9 8 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 169874602358305 0 1 6 4 5 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e53 G with r7_9|b7_9
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 8067032297985 0 2 3 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 370501251585 0 2 6 7 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                      · rcases e15 G with r1_7|b1_7
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 30980719905 0 1 7 3 2 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 516311500065 0 1 7 3 2 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 169831731377185 0 1 3 2 4 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                                        · rcases e42 G with r5_6|b5_6
                                          · rcases e57 G with r8_11|b8_11
                                            · exact Or.inl (fast9 94577202573825 0 2 3 8 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 6895445225985 0 2 3 9 8 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 169840237372705 0 1 6 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169325668763425 0 1 7 6 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169767306867745 0 1 3 2 4 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169739121144865 0 1 3 2 4 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 176366540895265 0 1 3 2 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 148448574723105 0 1 8 2 3 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 289651844385 0 1 8 9 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 169532392245025 0 1 9 4 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169612654511905 0 1 8 9 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e27 G with r2_11|b2_11
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 113264739501345 0 1 8 3 2 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                    · exact Or.inr (fast10 169614533558305 0 1 8 9 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169532643899425 0 1 9 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e20 G with r2_4|b2_4
            · rcases e5 G with r0_7|b0_7
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 111070128648705 0 2 3 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 371919647745 0 5 4 2 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 169548252086305 0 1 9 8 5 4 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169694752931905 0 7 6 1 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169548134647585 0 1 9 8 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e42 G with r5_6|b5_6
          · rcases e38 G with r4_8|b4_8
            · rcases e31 G with r3_7|b3_7
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3329683383585 0 1 10 7 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167156911583745 0 2 3 7 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 30942857505 0 1 7 6 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 169737980315425 0 1 7 6 4 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169806951634465 0 1 6 7 3 2 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169758633002785 0 1 6 4 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169737162426145 0 1 6 5 4 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e45 G with r5_9|b5_9
      · rcases e22 G with r2_6|b2_6
        · rcases e31 G with r3_7|b3_7
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57755776845345 0 1 11 10 7 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · rcases e27 G with r2_11|b2_11
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 95138635318305 0 1 7 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · exact Or.inr (fast10 169768045084705 0 1 7 6 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169694208489505 0 1 6 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169832721436705 0 1 6 7 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169831647695905 0 1 6 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169767228178465 0 1 6 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e30 G with r3_6|b3_6
    · rcases e44 G with r5_8|b5_8
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 129778150552065 0 2 3 6 7 10 11 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_0 G r0_5))
        · exact Or.inr (fast10 169841316462625 0 1 6 7 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169832726659105 0 1 6 7 5 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 169532682698785 0 1 9 4 5 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_239 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (r7_10 : G.red 7 10) (b1_6 : G.blue 1 6) (b4_11 : G.blue 4 11) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e45 G with r5_9|b5_9
  · rcases e38 G with r4_8|b4_8
    · rcases e8 G with r0_10|b0_10
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 6628553798145 0 2 3 6 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
        · rcases e58 G with r9_10|b9_10
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 5941023486465 0 2 3 7 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57552568518945 0 1 11 10 9 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e44 G with r5_8|b5_8
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 5941073805825 0 2 6 7 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 9915056075265 0 2 3 8 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 150938041332225 0 2 3 9 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3603483232545 0 1 10 9 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 169463680349200 1 9 3 2 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 6970736347425 0 1 4 5 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 141464750421520 1 4 5 6 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167140637540865 0 2 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 176147212621345 0 1 9 8 3 2 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 176073921348880 1 9 8 3 2 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_1 G b1_11))
                · exact Or.inr (fast10 106279813469200 1 6 7 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
          · rcases e29 G with r3_5|b3_5
            · rcases e2 G with r0_4|b0_4
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57196088489505 0 1 11 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 9923643912705 0 2 3 5 4 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e13 G with r1_5|b1_5
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 9919347820065 0 1 5 4 8 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 509359441185 0 1 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 151139902309665 0 1 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 113284061152545 0 1 5 3 2 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 129766400458785 0 1 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 8828578125345 0 1 4 5 3 2 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 8819987215905 0 1 5 4 8 2 3 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 57902467536400 1 4 11 10 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 130105893986560 2 3 6 8 9 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_2 G b2_7))
                          · exact Or.inr (fast10 92567400524065 0 1 9 10 11 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 151321699382800 1 5 4 6 7 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                    · exact Or.inr (fast10 130105884051745 0 1 6 8 9 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 92567434323745 0 1 9 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · exact Or.inr (fast10 151321133405200 1 6 7 2 3 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
      · rcases e33 G with r3_9|b3_9
        · rcases e48 G with r6_8|b6_8
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57206122217505 0 1 11 10 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 9094434927105 0 2 3 9 8 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
              · exact Or.inr (fast10 134141552649505 0 1 6 7 2 3 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 169549823510305 0 1 9 8 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169532677702945 0 1 9 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e9 G with r0_11|b0_11
      · rcases e34 G with r3_10|b3_10
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 7922220295425 0 5 9 8 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
          · exact Or.inr (fast10 105779038615585 0 1 9 8 4 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 130469060957200 1 6 7 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 176147178821665 0 1 9 8 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
  · rcases e4 G with r0_6|b0_6
    · rcases e40 G with r4_10|b4_10
      · rcases e44 G with r5_8|b5_8
        · rcases e34 G with r3_10|b3_10
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 4978024722945 0 2 3 10 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
            · rcases e16 G with r1_8|b1_8
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 7711086892065 0 1 8 2 3 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · rcases e9 G with r0_11|b0_11
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 7711765189665 0 1 8 2 3 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 3807639520545 0 1 10 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 3805351003425 0 1 10 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 167140632056865 0 1 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 6612253627425 0 1 8 2 3 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) r4_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 3805346564385 0 1 10 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 60490329384225 0 1 11 8 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e7 G with r0_9|b0_9
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 167138659095585 0 1 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e6 G with r0_8|b0_8
                                            · rcases e1 G with r0_3|b0_3
                                              · exact Or.inl (fast9 7716065387265 0 3 2 8 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 53191145466145 0 1 11 4 5 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 663094773025 0 1 6 3 2 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 123833631139105 0 1 6 7 2 3 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 7711770412065 0 1 8 2 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 141464183457040 1 6 7 3 2 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 169669518917665 0 1 6 7 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169463927572240 1 9 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 176130003146785 0 1 9 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 106215388959760 1 6 7 2 3 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 130430415688720 1 6 7 2 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_1 G b1_9))
        · exact Or.inr (fast10 106279813469200 1 6 7 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 113937741272080 1 6 7 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_1 G b1_9))
    · exact Or.inr (fast10 105761862940705 0 1 9 5 4 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_240 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (r5_9 : G.red 5 9) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 57196089472545 0 1 11 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
  · rcases e25 G with r2_9|b2_9
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 57745843030305 0 1 11 10 8 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e1 G with r0_3|b0_3
        · rcases e4 G with r0_6|b0_6
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 53218945308705 0 1 11 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 95137830019905 0 3 2 1 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
              · exact Or.inr (fast10 76593880379920 1 2 3 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 132167317676065 0 1 9 8 4 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 167351085801505 0 1 9 8 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
    · rcases e2 G with r0_4|b0_4
      · rcases e13 G with r1_5|b1_5
        · rcases e9 G with r0_11|b0_11
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 167568154309185 0 2 3 1 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 167430713267745 0 1 5 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e4 G with r0_6|b0_6
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 298654397985 0 1 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 167422123341345 0 1 5 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 75892226295585 0 1 5 11 10 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 75894373746465 0 1 5 11 10 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 76375410081825 0 1 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 94590366646305 0 1 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 94588068206625 0 1 5 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 76381704882465 0 1 4 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 57610702159905 0 1 11 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 94592480577825 0 1 5 4 11 10 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 130430727784720 1 4 5 7 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_1 G b1_9))
                                          · exact Or.inr (fast10 581267859745 0 1 4 5 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 57902724685840 1 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 94590618173505 0 4 5 1 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 129951366403105 0 1 9 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 57610702159905 0 1 11 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 74395148427280 1 3 10 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 111777606476560 1 3 2 7 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 94590366515265 0 4 5 1 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 74395399102480 1 3 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                · rcases e41 G with r4_11|b4_11
                  · rcases e46 G with r5_10|b5_10
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 94588068202785 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 167422123341345 0 1 5 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 140738649745185 0 1 5 7 6 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 158773216806945 0 1 5 7 6 9 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 148461000329505 0 1 5 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 148803441330465 0 1 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 148459843306785 0 1 5 3 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 95285866020880 1 4 5 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                      · exact Or.inr (fast10 88549512931105 0 1 4 5 11 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 148794853884705 0 1 2 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · exact Or.inr (fast10 94560055804705 0 1 2 3 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 132304756291105 0 1 3 8 9 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 9004842898465 0 1 9 2 3 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 132150137869345 0 1 9 2 3 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 186025888863265 0 1 9 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 130430978459920 1 5 4 6 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_1 G b1_9))
      · exact Or.inr (fast10 113458155246625 0 1 9 2 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_241 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (r5_9 : G.red 5 9) (b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (r2_5 : G.red 2 5) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · exact Or.inl (fast9 94588946614305 0 1 7 6 11 10 8 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_5 (r5_0 G r0_5))
  · rcases e37 G with r4_7|b4_7
    · exact Or.inl (fast9 92373851308545 0 2 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 75892131919905 0 1 6 11 10 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 130041278104065 0 2 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
        · rcases e46 G with r5_10|b5_10
          · rcases e25 G with r2_9|b2_9
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 95147290272000 2 3 7 6 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
              · rcases e38 G with r4_8|b4_8
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 94588947137025 0 2 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 132230610420225 0 2 8 9 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 148451407245825 0 2 3 8 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 111070128648705 0 2 3 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 74238519174945 0 1 10 11 8 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                              · exact Or.inr (fast10 94783394086945 0 1 9 8 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 73669334881825 0 1 10 11 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 57618505203745 0 1 11 10 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e20 G with r2_4|b2_4
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 148795004301825 0 2 3 8 9 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 111070128648705 0 2 3 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 150856550864385 0 5 9 8 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 225391773985 0 1 9 8 4 5 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 169550014677025 0 1 9 8 4 5 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 150859116017185 0 1 9 8 4 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
            · rcases e40 G with r4_10|b4_10
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 113266971390465 0 2 3 8 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 150996604974625 0 1 6 8 9 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
              · exact Or.inr (fast10 113458691986465 0 1 9 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 95138702426625 0 2 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · exact Or.inr (fast10 129745112303905 0 1 6 4 5 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))

theorem b910_242 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (r5_9 : G.red 5 9) (_b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (r2_5 : G.red 2 5) (_b6_11 : G.blue 6 11) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 94589198272545 0 1 6 7 11 10 8 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) r2_5 (r5_0 G r0_5))
  · rcases e15 G with r1_7|b1_7
    · exact Or.inl (fast9 75892886894625 0 1 7 11 10 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 130041026445825 0 2 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
      · rcases e20 G with r2_4|b2_4
        · rcases e25 G with r2_9|b2_9
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 111069876990465 0 2 3 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 111069743297025 0 2 3 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
              · rcases e10 G with r1_2|b1_2
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 148805857051425 0 1 2 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 95138954084865 0 2 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 131960279139105 0 1 2 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                        · exact Or.inr (fast10 150859199575585 0 1 9 8 6 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                      · exact Or.inr (fast10 113252441347105 0 1 6 2 3 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 94560056787745 0 1 2 3 11 10 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_6 (b6_0 G b0_6))
          · rcases e46 G with r5_10|b5_10
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 131960279151105 0 2 3 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
              · exact Or.inr (fast10 92948360357665 0 1 7 10 11 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
            · exact Or.inr (fast10 113456032863265 0 1 9 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e42 G with r5_6|b5_6
          · exact Or.inl (fast9 111069876990465 0 2 3 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
          · exact Or.inr (fast10 92359959799585 0 1 7 10 11 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))

theorem b910_243 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (r5_9 : G.red 5 9) (b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (r2_5 : G.red 2 5) (b6_11 : G.blue 6 11) (b7_11 : G.blue 7 11) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e18 G with r1_10|b1_10
    · exact Or.inl (fast9 73701645457185 0 1 10 11 4 5 2 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_3 G r3_8) (r3_0 G r0_3))
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 130038734791425 0 3 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 148803441730305 0 3 2 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
        · exact Or.inr (fast10 113458155246625 0 1 9 2 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
  · rcases e10 G with r1_2|b1_2
    · rcases e37 G with r4_7|b4_7
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 5516727681825 0 1 2 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 35490469665 0 1 6 7 4 5 2 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_3 G r3_8) (r3_0 G r0_3))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 362766926625 0 1 2 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 363082482465 0 1 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 516476474145 0 1 2 7 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                · rcases e44 G with r5_8|b5_8
                  · rcases e2 G with r0_4|b0_4
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 23464526625 0 1 2 3 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e13 G with r1_5|b1_5
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 19169563425 0 1 2 8 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167499435885345 0 1 2 3 9 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 186043034789665 0 1 9 8 6 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 71096609232400 1 5 4 11 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 57764525143585 0 1 11 10 7 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 23464526625 0 1 2 3 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 158554707887905 0 1 9 8 6 7 2 3 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132167322959905 0 1 9 8 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · rcases e8 G with r0_10|b0_10
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 130313612182305 0 1 2 3 8 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 10411007353665 0 3 2 1 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e22 G with r2_6|b2_6
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 516811690785 0 1 2 6 7 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                · rcases e48 G with r6_8|b6_8
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 580702463265 0 1 7 6 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 10329404228385 0 1 2 3 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 581272879905 0 1 2 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e4 G with r0_6|b0_6
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 151066892059425 0 1 2 3 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 573219816225 0 1 2 3 8 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 10338126005025 0 1 2 4 5 9 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_0 G r0_10))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 444937274145 0 1 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 151075480142625 0 1 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 96983203643425 0 1 9 8 11 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 149096941944865 0 1 4 5 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 151075480142625 0 1 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 94783930826785 0 1 9 8 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e5 G with r0_7|b0_7
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 151066892059425 0 1 2 3 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 151076067083265 0 7 6 2 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 371921548065 0 1 2 5 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 149161613869840 1 4 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 151006761468705 0 1 2 3 9 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 148643063940385 0 1 9 3 2 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 88186962863905 0 1 9 8 11 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 158555702724385 0 1 9 8 5 4 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 141400641590305 0 1 4 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e20 G with r2_4|b2_4
                      · rcases e29 G with r3_5|b3_5
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 443800388385 0 1 2 6 7 9 8 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_0 G r0_5))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167568154313505 0 1 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 186043042496545 0 1 9 8 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 95285866020880 1 4 5 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 95285862875920 1 4 2 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 113475277422625 0 1 9 8 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 10411007361825 0 1 2 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e57 G with r8_11|b8_11
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 151075479888705 0 3 2 1 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 167814944212240 1 5 4 3 2 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                  · exact Or.inr (fast10 149161613866000 1 4 3 2 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
        · rcases e48 G with r6_8|b6_8
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 434671491105 0 1 7 6 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
            · rcases e20 G with r2_4|b2_4
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 581272879905 0 1 2 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e44 G with r5_8|b5_8
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 113284062941985 0 1 2 4 5 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167499435885345 0 1 2 3 9 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 376218600225 0 1 2 3 9 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 498273192225 0 1 6 8 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 3740926497825 0 1 10 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 130313612182305 0 1 2 3 8 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 224791111425 0 3 9 8 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 169326460490785 0 1 6 2 3 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169549580664865 0 1 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169532568589345 0 1 9 2 3 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 113252437891105 0 1 6 4 5 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 134366313644065 0 1 9 8 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169532400812065 0 1 9 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169550399537185 0 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e44 G with r5_8|b5_8
                · rcases e33 G with r3_9|b3_9
                  · rcases e42 G with r5_6|b5_6
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 573219816225 0 1 2 3 8 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                      · exact Or.inr (fast10 169532107163425 0 1 9 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169325668763425 0 1 7 6 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169533214442785 0 1 9 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169548134647585 0 1 9 8 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e43 G with r5_7|b5_7
            · rcases e28 G with r3_4|b3_4
              · rcases e25 G with r2_9|b2_9
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167155836740385 0 1 2 5 4 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 6893430412065 0 1 2 9 8 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                    · exact Or.inr (fast10 186042506739745 0 1 9 8 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 64216606197025 0 1 11 3 2 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169549823967265 0 1 9 8 6 7 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169550368079905 0 1 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e38 G with r4_8|b4_8
      · rcases e52 G with r7_8|b7_8
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 22606682145 0 1 6 7 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
          · rcases e50 G with r6_10|b6_10
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 5524209825825 0 1 7 6 10 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167148973720065 0 2 5 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e25 G with r2_9|b2_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3325723441185 0 1 10 6 7 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 148452701909505 0 2 3 8 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 9923392250625 0 3 2 5 4 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 98958603404065 0 1 2 3 11 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e28 G with r3_4|b3_4
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3325723441185 0 1 10 6 7 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 7724906852865 0 2 3 4 5 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 148452701909505 0 2 3 8 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                              · exact Or.inr (fast10 105762117932065 0 1 9 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 185819735671585 0 1 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186025888863265 0 1 9 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176220770075425 0 1 2 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · rcases e44 G with r5_8|b5_8
              · rcases e39 G with r4_9|b4_9
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 361590331425 0 1 7 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 111548900585985 0 2 3 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 444684644865 0 2 3 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3740921075745 0 1 10 5 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167568153588225 0 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 6893430085665 0 1 4 9 8 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 57690006393345 0 2 11 10 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 371390165505 0 2 3 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 563805096225 0 1 8 7 6 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 132356296099105 0 1 4 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 149097189487120 1 2 3 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 129755262523425 0 1 8 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e31 G with r3_7|b3_7
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 564378227745 0 1 8 2 3 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 507973743105 0 2 3 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 4891973421345 0 1 8 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 176291354067745 0 1 2 3 9 8 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 129743892005665 0 1 2 3 7 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                                      · rcases e25 G with r2_9|b2_9
                                        · rcases e8 G with r0_10|b0_10
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 57690006393345 0 2 11 10 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 10330478948865 0 2 3 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 129743892005665 0 1 2 3 7 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                                          · exact Or.inr (fast10 98958604387105 0 1 2 3 11 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 123433242879265 0 1 8 9 2 3 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 149097193603105 0 1 4 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 96759614685985 0 1 2 3 11 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 167814946435600 1 2 3 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                · rcases e42 G with r5_6|b5_6
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 30942861345 0 1 7 6 5 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 31763699745 0 1 4 5 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 633096652065 0 1 8 3 2 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 632524146465 0 1 8 7 6 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150651723067905 0 2 3 8 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169670653395745 0 1 2 3 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 132219115221520 1 2 3 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                          · exact Or.inr (fast10 76529455870480 1 2 3 11 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 95247208629025 0 1 2 3 11 10 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 76555234128400 1 2 3 11 10 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_1 G b1_9))
              · exact Or.inr (fast10 71096045351440 1 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
        · rcases e42 G with r5_6|b5_6
          · rcases e7 G with r0_9|b0_9
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 653712717345 0 1 7 6 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e47 G with r5_11|b5_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 74320119363105 0 1 10 11 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 644299982625 0 1 6 5 4 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 111070411764225 0 2 3 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 95137825001985 0 2 4 5 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                          · exact Or.inr (fast10 169476272588560 1 9 8 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 169622872011280 1 2 3 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 71096864223760 1 2 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 88689045029665 0 1 2 3 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 71096865206800 1 2 3 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 76593880379920 1 2 3 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_1 G b1_9))

theorem b910_244 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (r5_9 : G.red 5 9) (b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (r2_5 : G.red 2 5) (b6_11 : G.blue 6 11) (b7_11 : G.blue 7 11) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e26 G with r2_10|b2_10
    · rcases e15 G with r1_7|b1_7
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 5528505288225 0 1 7 6 10 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 378836289825 0 1 7 6 9 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 30947173665 0 1 7 6 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
            · rcases e52 G with r7_8|b7_8
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 148452064384545 0 1 7 8 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                · rcases e39 G with r4_9|b4_9
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 361592420385 0 1 7 8 9 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_5 (r5_0 G r0_5))
                    · exact Or.inr (fast10 129949948813345 0 1 9 6 7 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                  · exact Or.inr (fast10 105761293510945 0 1 9 4 5 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 129967186815265 0 1 9 8 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
      · rcases e44 G with r5_8|b5_8
        · rcases e14 G with r1_6|b1_6
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 379087948065 0 1 6 7 9 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 31195498785 0 1 6 7 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 31198828065 0 1 6 7 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e46 G with r5_10|b5_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 8818701395745 0 1 6 7 8 3 2 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 4428171601185 0 1 6 10 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 148459899343905 0 1 6 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                          · exact Or.inr (fast10 129967186815265 0 1 9 8 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 158554464428065 0 1 9 8 7 6 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 167333091254305 0 1 9 7 6 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
          · rcases e39 G with r4_9|b4_9
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 111548900585985 0 2 3 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · rcases e46 G with r5_10|b5_10
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167486552420865 0 2 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3805351007265 0 1 10 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 6004374254625 0 1 3 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 3806760272385 0 2 10 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 94588068202785 0 1 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 23776749345 0 1 5 4 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 436060031265 0 1 5 4 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 371635521825 0 1 5 4 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 148803440347425 0 1 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 148659102591265 0 1 9 8 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 4430412932385 0 1 5 10 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 132229164763425 0 1 8 9 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 88250958391585 0 1 8 9 11 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 113612672772385 0 1 6 8 9 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 113251901024545 0 1 6 4 5 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 167487391269120 2 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                                · exact Or.inr (fast10 148435767699745 0 1 5 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 589827551745 0 2 3 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e48 G with r6_8|b6_8
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 73690743570945 0 2 10 11 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 94783351597345 0 1 9 8 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 92802297932065 0 1 7 10 11 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 129743851923745 0 1 5 4 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 149097189225505 0 1 3 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e22 G with r2_6|b2_6
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 94588069185825 0 1 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 24028407585 0 1 5 4 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 4840431651105 0 1 5 10 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 167350549061665 0 1 9 8 7 6 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                              · exact Or.inr (fast10 158911192932385 0 1 5 4 6 7 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_0 G b0_3))
                          · exact Or.inr (fast10 129967186815265 0 1 9 8 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 158554464428065 0 1 9 8 7 6 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
                · rcases e23 G with r2_7|b2_7
                  · rcases e48 G with r6_8|b6_8
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167144644085505 0 5 4 8 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 507973731105 0 1 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 185818916791105 0 3 2 1 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 167349197381665 0 1 9 8 6 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 129744575441185 0 1 6 4 5 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
            · rcases e47 G with r5_11|b5_11
              · rcases e16 G with r1_8|b1_8
                · rcases e25 G with r2_9|b2_9
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 148803446387745 0 1 3 2 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 148459849208865 0 1 4 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 113265137943585 0 1 8 2 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 148448406945825 0 1 8 3 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 5512432714785 0 1 8 2 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 148448406930465 0 1 8 2 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 148859280966945 0 1 8 3 2 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 111327817476385 0 1 4 9 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 14052517665 0 1 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 131955444156705 0 1 8 7 6 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 167333911109665 0 1 9 4 5 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                            · exact Or.inr (fast10 167423848456225 0 1 4 9 8 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 148859280966945 0 1 8 3 2 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · exact Or.inr (fast10 95040160966945 0 1 6 7 11 10 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57725803800865 0 1 11 10 7 6 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 167415510310945 0 1 8 9 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
              · rcases e23 G with r2_7|b2_7
                · rcases e48 G with r6_8|b6_8
                  · rcases e27 G with r2_11|b2_11
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3330052457505 0 1 10 2 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 31517586465 0 1 3 2 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e25 G with r2_9|b2_9
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 129755266958625 0 1 8 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 14874592545 0 1 8 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167550974691105 0 1 8 4 5 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 427757405985 0 1 8 4 5 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 14337722145 0 1 8 3 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                                            · rcases e52 G with r7_8|b7_8
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 111063635887905 0 1 8 6 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                · exact Or.inr (fast10 113458411773985 0 1 9 4 5 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 158764599058465 0 1 6 7 8 9 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 113812347831585 0 1 8 3 2 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 148849226493985 0 1 3 5 4 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 111051806386465 0 1 6 7 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 92359923050785 0 1 7 10 11 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 88511816902945 0 1 6 7 11 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 167415510310945 0 1 8 9 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · exact Or.inr (fast10 148641922984225 0 1 9 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 158764347400225 0 1 7 6 8 9 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
                · exact Or.inr (fast10 113251901024545 0 1 6 4 5 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 158555283300385 0 1 9 8 5 4 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_0 G b0_3))
    · rcases e47 G with r5_11|b5_11
      · rcases e39 G with r4_9|b4_9
        · rcases e48 G with r6_8|b6_8
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 434672961825 0 1 7 6 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e13 G with r1_5|b1_5
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 23457990945 0 1 5 4 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 379688585505 0 1 5 4 9 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 76373112129825 0 1 5 11 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 6970735364385 0 1 5 4 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 92566863784225 0 1 9 10 11 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 167349111400225 0 1 9 8 5 4 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
              · exact Or.inr (fast10 131943093283105 0 1 5 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 132166428174625 0 1 9 8 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 132149248567585 0 1 9 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 61574635432225 0 1 11 5 4 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 167351085801505 0 1 9 8 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))

theorem b910_245 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (r5_9 : G.red 5 9) (b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e52 G with r7_8|b7_8
    · rcases e1 G with r0_3|b0_3
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 150993877021185 0 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e33 G with r3_9|b3_9
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 150931173814785 0 2 3 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 572364191265 0 1 6 7 8 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e38 G with r4_8|b4_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 151131315843585 0 2 3 8 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e55 G with r7_11|b7_11
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 111069876990465 0 2 3 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 94589198795265 0 2 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 508224418305 0 2 3 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 500772975105 0 2 3 8 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 113268229681665 0 2 3 8 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 150656447296545 0 1 3 2 8 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 129766145405985 0 1 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 70577494185505 0 1 9 11 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 167814946431760 1 3 2 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                            · exact Or.inr (fast10 111051808602145 0 1 6 7 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 76373117444865 0 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 150929453494785 0 2 3 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 572968154145 0 1 3 2 8 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 24032719905 0 1 3 2 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 380377458465 0 1 4 5 9 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 113939194205200 1 4 5 2 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_1 G b1_9))
                              · exact Or.inr (fast10 167814946431760 1 3 2 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
                        · exact Or.inr (fast10 111051808602145 0 1 6 7 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 150635833226785 0 1 6 4 5 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                · rcases e4 G with r0_6|b0_6
                  · rcases e31 G with r3_7|b3_7
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 95138903765505 0 2 3 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · exact Or.inr (fast10 71095440397840 1 6 7 11 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 176074488313360 1 9 8 4 5 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_1 G b1_11))
                  · exact Or.inr (fast10 158553187125025 0 1 9 8 4 5 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_0 G b0_6))
          · exact Or.inr (fast10 185957174621200 1 9 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
      · exact Or.inr (fast10 57176056375585 0 1 11 10 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 176073349699600 1 9 8 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_1 G b1_11))
  · exact Or.inr (fast10 63774231315745 0 1 11 3 2 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))

theorem b910_246 (_r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (_r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (r5_9 : G.red 5 9) (b1_11 : G.blue 1 11) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e29 G with r3_5|b3_5
    · rcases e20 G with r2_4|b2_4
      · rcases e13 G with r1_5|b1_5
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 148459843306785 0 1 5 3 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
          · rcases e5 G with r0_7|b0_7
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 130041278103585 0 1 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 148462258636065 0 1 5 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 7724904498465 0 1 5 3 2 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 509359441185 0 1 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e23 G with r2_7|b2_7
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 9931695605025 0 1 5 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167568154444545 0 4 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 10412614501665 0 1 5 3 2 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 6895975794465 0 1 5 9 8 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 186043068339745 0 1 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176129184274465 0 1 9 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 183844330296865 0 1 9 8 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 10411007235105 0 1 4 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 57902148781840 1 4 11 10 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 130038728558625 0 1 5 9 8 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                        · exact Or.inr (fast10 134366307046945 0 1 9 8 3 2 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 130038728558625 0 1 5 9 8 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
              · exact Or.inr (fast10 123371476506145 0 1 9 8 3 2 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 130469633163280 1 5 4 6 7 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 185970054284560 1 9 8 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
    · exact Or.inr (fast10 185970059526160 1 9 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
  · exact Or.inr (fast10 113475335114785 0 1 9 8 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_247 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (r2_8 : G.red 2 8) (b7_10 : G.blue 7 10) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e9 G with r0_11|b0_11
    · rcases e20 G with r2_4|b2_4
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 167568149394465 0 1 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e4 G with r0_6|b0_6
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 129766145405985 0 1 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 167155838825505 0 1 3 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e25 G with r2_9|b2_9
                · rcases e21 G with r2_5|b2_5
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 167568988177665 0 6 7 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e10 G with r1_2|b1_2
                        · rcases e53 G with r7_9|b7_9
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 130038734783265 0 1 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 6006663021345 0 1 2 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 6006666953505 0 1 2 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 167569558340385 0 1 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 57684000252160 2 3 11 10 5 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_2 G b2_6))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 167568992109825 0 6 7 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 130038734783265 0 1 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 167568149329185 0 1 3 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 167568182625585 0 6 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 93085673938960 1 6 7 10 11 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 169550399537185 0 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 71096045351440 1 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 167333910126625 0 1 9 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57764468957440 2 3 11 10 7 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5))
                · exact Or.inr (fast10 57901905813760 2 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 167155836728865 0 1 3 5 4 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 132150142984225 0 1 9 4 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · rcases e48 G with r6_8|b6_8
        · rcases e5 G with r0_7|b0_7
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 167156419417665 0 7 6 1 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 93047020349200 1 6 7 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_1 G b1_9))
          · exact Or.inr (fast10 150841940342305 0 1 9 5 4 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
        · exact Or.inr (fast10 57755878170880 2 3 11 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
    · rcases e23 G with r2_7|b2_7
      · rcases e44 G with r5_8|b5_8
        · rcases e16 G with r1_8|b1_8
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 129763856888865 0 1 3 2 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · rcases e48 G with r6_8|b6_8
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 23464522785 0 1 3 2 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                · rcases e22 G with r2_6|b2_6
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 28040247585 0 1 3 4 5 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 7722445059105 0 1 3 2 6 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 516814812705 0 1 3 6 7 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                          · exact Or.inr (fast10 186025892995105 0 1 9 5 4 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186025888863265 0 1 9 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176129751488545 0 1 9 5 4 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
              · rcases e20 G with r2_4|b2_4
                · rcases e26 G with r2_10|b2_10
                  · rcases e1 G with r0_3|b0_3
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 92373841385505 0 1 8 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 113285409027105 0 1 3 2 7 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 516848366625 0 1 3 2 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 7732393423905 0 1 3 2 7 6 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 111566079931425 0 1 3 2 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 435675174945 0 1 4 5 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 113284062918945 0 1 3 4 5 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 24029394465 0 1 4 5 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 509227579425 0 1 3 4 5 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 4413352998945 0 1 8 10 5 4 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_0 G r0_7))
                                              · exact Or.inr (fast10 186023733056545 0 1 9 2 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 150859207278625 0 1 9 8 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 129763851343905 0 1 4 5 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 186189101605120 2 3 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                                      · exact Or.inr (fast10 176405453554465 0 1 2 3 4 5 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 186189101596705 0 1 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 167333910126625 0 1 9 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 183843474675745 0 1 9 8 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 57755878170880 2 3 11 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
          · exact Or.inr (fast10 186107498463265 0 1 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186043073953825 0 1 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 176130003146785 0 1 9 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
  · rcases e27 G with r2_11|b2_11
    · rcases e7 G with r0_9|b0_9
      · rcases e10 G with r1_2|b1_2
        · rcases e44 G with r5_8|b5_8
          · rcases e1 G with r0_3|b0_3
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 76510555276065 0 1 2 11 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
              · rcases e37 G with r4_7|b4_7
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 5516727681825 0 1 2 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 92373851308545 0 2 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 75894495904545 0 1 2 11 10 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e16 G with r1_8|b1_8
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 516848616225 0 1 2 4 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 76519145079585 0 1 2 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 76418901225505 0 1 3 11 10 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 150923663245345 0 1 8 9 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 132150389400865 0 1 9 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · rcases e22 G with r2_6|b2_6
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 113285476123425 0 1 2 6 7 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 76519145079585 0 1 2 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 129763923985185 0 1 2 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e4 G with r0_6|b0_6
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 26935333665 0 1 2 7 6 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 23458977825 0 1 4 5 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 75894377939745 0 1 2 11 10 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 113285190911265 0 1 6 7 2 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                                      · rcases e6 G with r0_8|b0_8
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 150660279436065 0 1 2 6 7 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e32 G with r3_8|b3_8
                                                · rcases e59 G with r9_11|b9_11
                                                  · exact Or.inl (fast9 151141308433185 0 1 2 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e20 G with r2_4|b2_4
                                                    · exact Or.inl (fast9 94590365533185 0 5 4 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 132356301398800 1 3 2 4 5 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                                · exact Or.inr (fast10 132231748460560 1 3 8 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 75894085423905 0 1 2 11 10 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 169532682698785 0 1 9 4 5 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 57692591038480 1 3 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                                        · exact Or.inr (fast10 71031620841505 0 1 3 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 36093334305 0 1 2 4 5 7 6 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 113285215064865 0 1 2 7 6 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 75902641804065 0 1 2 11 10 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 27189080865 0 1 2 6 7 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 132150142001185 0 1 9 5 4 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 70886730575905 0 1 3 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 148724421885985 0 1 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 148797431099425 0 1 3 8 9 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 132150137742625 0 1 9 4 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 75898923516705 0 1 2 11 10 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 113903119893825 0 7 6 1 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 113937741272080 1 6 7 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_1 G b1_9))
                              · exact Or.inr (fast10 129951219419425 0 1 9 5 4 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e20 G with r2_4|b2_4
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167156426015745 0 7 6 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 113902536107265 0 3 5 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 176366796746785 0 1 3 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 111778537415440 1 3 2 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 76384534147105 0 1 3 11 10 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 126461022738465 0 1 10 8 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 130430986101520 1 3 2 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_1 G b1_9))
                    · exact Or.inr (fast10 169463675914000 1 9 5 4 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
            · exact Or.inr (fast10 167333910126625 0 1 9 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
          · exact Or.inr (fast10 57901905813520 1 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
        · exact Or.inr (fast10 76555235111440 1 2 3 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_1 G b1_9))
      · exact Or.inr (fast10 76555235110945 0 1 3 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 76555235107600 1 3 2 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_1 G b1_9))

theorem b910_248 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (b2_8 : G.blue 2 8) (r1_7 : G.red 1 7) (r5_10 : G.red 5 10) (r7_10 : G.red 7 10) (b3_9 : G.blue 3 9) (r6_10 : G.red 6 10) (_b4_9 : G.blue 4 9) (b3_4 : G.blue 3 4) (r7_11 : G.red 7 11) (r3_8 : G.red 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 4841317370145 0 1 7 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
  · rcases e5 G with r0_7|b0_7
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 4420336641825 0 1 7 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 4841238726945 0 1 7 10 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 4428922259745 0 1 7 10 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e43 G with r5_7|b5_7
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 92802163706145 0 1 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 6628295346465 0 1 5 7 6 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e8 G with r0_10|b0_10
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 5940749306145 0 1 7 5 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e23 G with r2_7|b2_7
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 3952781325825 0 5 10 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 151341766047265 0 1 5 4 8 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 151321699382800 1 5 4 6 7 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                      · exact Or.inr (fast10 186397289109025 0 1 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 169831600260385 0 1 5 4 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 94589188868385 0 1 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 5940812220705 0 1 7 6 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 151321131185680 1 6 7 5 4 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 5528501651745 0 1 7 6 10 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · exact Or.inr (fast10 234771465505 0 1 9 3 2 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
end WildCycles.Offset
