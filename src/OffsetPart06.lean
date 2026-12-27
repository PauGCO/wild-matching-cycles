import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_124 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e41 G with r4_11|b4_11
    · rcases e17 G with r1_9|b1_9
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 5723453325345 0 1 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 94781346154785 0 1 9 8 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · exact Or.inr (fast10 141465069309985 0 1 5 4 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
      · rcases e8 G with r0_10|b0_10
        · rcases e33 G with r3_9|b3_9
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 10171934257665 0 2 3 9 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 10183376328225 0 1 8 9 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
              · rcases e21 G with r2_5|b2_5
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 113250578794785 0 1 7 6 4 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 10193685983745 0 2 3 9 8 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 10192066916865 0 2 3 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 63187559146785 0 1 11 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 6893431372065 0 1 3 9 8 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 5723453333760 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 130038733812225 0 2 3 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 727866037825 0 4 5 1 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 130469161092385 0 1 7 3 2 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 10411005142305 0 1 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 88688763830305 0 1 4 5 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 93086808244240 1 5 4 10 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_1 G b1_9))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 165223104786945 0 2 3 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 176430968230945 0 1 5 2 3 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
          · rcases e15 G with r1_7|b1_7
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 6894235683105 0 1 7 9 8 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 113250578794785 0 1 7 6 4 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 130432120149025 0 1 5 2 3 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
            · rcases e40 G with r4_10|b4_10
              · rcases e21 G with r2_5|b2_5
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 10412698632705 0 2 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e14 G with r1_6|b1_6
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 6619669170465 0 1 6 7 8 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 6893473335585 0 1 6 9 8 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 9896734520865 0 1 6 7 5 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 97857659500065 0 1 6 7 11 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 9896737466145 0 1 6 7 4 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_0 G r0_10))
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 9896737596705 0 1 6 7 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 150633150961185 0 1 6 4 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 71096291329825 0 1 5 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 113938238052385 0 1 5 4 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 113976707940385 0 1 5 7 6 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 106280126547745 0 1 5 7 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 92371868420385 0 1 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 150633687832065 0 7 6 4 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 148461258481920 2 3 4 6 7 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 3299982412065 0 1 10 5 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 108853669923105 0 1 10 4 5 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 3659413293345 0 1 10 8 9 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e39 G with r4_9|b4_9
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 144396808227105 0 1 10 8 9 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 106280126547745 0 1 5 7 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                            · rcases e34 G with r3_10|b3_10
                                              · rcases e27 G with r2_11|b2_11
                                                · rcases e35 G with r3_11|b3_11
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 108851810030625 0 1 10 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                    · rcases e54 G with r7_10|b7_10
                                                      · exact Or.inl (fast9 144037188602145 0 1 10 7 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                      · exact Or.inr (fast10 167497184837665 0 1 5 4 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 141109694328865 0 1 5 4 9 8 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 141083924522785 0 1 5 4 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 148780505915425 0 1 5 4 9 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 3712009865505 0 1 10 7 6 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e2 G with r0_4|b0_4
                                                · rcases e30 G with r3_6|b3_6
                                                  · exact Or.inl (fast9 3299701516065 0 1 10 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                  · rcases e48 G with r6_8|b6_8
                                                    · exact Or.inl (fast9 3325462808865 0 1 10 7 6 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e12 G with r1_4|b1_4
                                                      · exact Or.inl (fast9 129743789951265 0 1 4 6 7 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_0 G r0_2))
                                                      · exact Or.inr (fast10 727330285345 0 1 4 5 7 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 509014070305 0 1 6 2 3 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 711223174945 0 1 5 4 8 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 93085732210465 0 1 7 10 11 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 372205975585 0 1 5 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 57610949034240 2 5 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7))
                                      · exact Or.inr (fast10 169623159005200 1 5 4 9 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                                    · exact Or.inr (fast10 74394823067425 0 1 10 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 76521872061985 0 1 6 11 10 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e12 G with r1_4|b1_4
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 10412443763745 0 1 4 2 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 10411007231265 0 1 4 3 2 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 9931692655905 0 1 4 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 111052973098785 0 1 4 3 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 115964117336865 0 1 2 3 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                              · rcases e5 G with r0_7|b0_7
                                                · exact Or.inl (fast9 5500115043105 0 1 2 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                · rcases e54 G with r7_10|b7_10
                                                  · rcases e30 G with r3_6|b3_6
                                                    · exact Or.inl (fast9 9897874121505 0 1 2 5 4 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                    · rcases e42 G with r5_6|b5_6
                                                      · exact Or.inl (fast9 9897876210465 0 1 2 3 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                      · rcases e58 G with r9_10|b9_10
                                                        · rcases e6 G with r0_8|b0_8
                                                          · exact Or.inl (fast9 8284998550305 0 1 2 3 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e24 G with r2_8|b2_8
                                                            · exact Or.inl (fast9 10476834719265 0 1 4 6 7 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                            · exact Or.inr (fast10 71096291325985 0 1 5 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 76311522476065 0 1 5 11 10 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_0 G b0_7))
                                                  · rcases e1 G with r0_3|b0_3
                                                    · exact Or.inl (fast9 8797258421025 0 1 2 7 6 4 5 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 76520868585505 0 1 5 11 10 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                            · rcases e39 G with r4_9|b4_9
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 6895687633185 0 1 4 9 8 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 149122716812065 0 1 2 3 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_0 G b0_9))
                                              · exact Or.inr (fast10 123833948914465 0 1 2 3 7 6 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 71096610088225 0 1 5 11 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 76555798738465 0 1 5 11 10 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 5525630813985 0 1 4 5 10 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 76448709763105 0 1 5 11 10 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 71096291325985 0 1 5 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 130430699917345 0 1 6 7 3 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 88688763830305 0 1 4 5 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 71096291329825 0 1 5 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e57 G with r8_11|b8_11
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 109148012742945 0 1 10 9 8 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · exact Or.inr (fast10 151322019254305 0 1 5 4 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 141465069309985 0 1 5 4 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 169760597950480 1 5 4 3 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e57 G with r8_11|b8_11
                  · rcases e58 G with r9_10|b9_10
                    · rcases e47 G with r5_11|b5_11
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 109148011759905 0 1 10 9 8 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 116028597338145 0 1 6 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 151075542086145 0 2 3 6 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 151076284465665 0 2 7 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 74394823067425 0 1 10 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 169623159005200 1 5 4 9 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 74356175706145 0 1 10 11 6 7 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 88687658436385 0 1 7 6 11 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 151322018993185 0 1 5 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                  · exact Or.inr (fast10 141465069048865 0 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 111740137541665 0 1 5 4 10 11 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_0 G b0_9))
        · rcases e23 G with r2_7|b2_7
          · rcases e45 G with r5_9|b5_9
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 290033371425 0 1 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 95147005313280 2 7 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                · exact Or.inr (fast10 169550142268705 0 1 9 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169623159857185 0 1 5 9 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169550142264865 0 1 9 8 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 88688762847265 0 1 5 4 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 93086809096225 0 1 5 10 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_125 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (b2_4 : G.blue 2 4) (r6_8 : G.red 6 8) (r6_11 : G.red 6 11) (r3_8 : G.red 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · exact Or.inl (fast9 94588937210145 0 1 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
  · rcases e3 G with r0_5|b0_5
    · exact Or.inl (fast9 111067981689345 0 2 3 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
    · rcases e59 G with r9_11|b9_11
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 88403379194145 0 1 4 6 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
        · rcases e50 G with r6_10|b6_10
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 94845890208000 2 3 8 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 92801408731425 0 1 6 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e44 G with r5_8|b5_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3328673417505 0 1 10 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167143070380545 0 2 3 8 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 185819195462785 0 5 4 2 3 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 726982415905 0 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e47 G with r5_11|b5_11
            · rcases e9 G with r0_11|b0_11
              · rcases e58 G with r9_10|b9_10
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 88251249926400 2 3 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 52806728124705 0 1 11 5 4 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 57176310249505 0 1 11 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 10584816117025 0 1 5 4 2 3 7 6 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_0 G b0_9))
              · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 167127506179105 0 1 4 2 3 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
      · rcases e46 G with r5_10|b5_10
        · rcases e54 G with r7_10|b7_10
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 6628544055585 0 1 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 6627190409505 0 1 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e44 G with r5_8|b5_8
                · rcases e26 G with r2_10|b2_10
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 8810962159905 0 1 8 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (fast10 727579841665 0 5 4 2 3 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167143038923265 0 2 3 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 185819161917505 0 5 4 1 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 130292944291105 0 1 7 3 2 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 726982415905 0 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 167814844671265 0 1 5 4 2 3 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
        · exact Or.inr (fast10 167813775246625 0 1 7 3 2 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))

theorem b910_126 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (b2_4 : G.blue 2 4) (r6_8 : G.red 6 8) (r6_11 : G.red 6 11) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e22 G with r2_6|b2_6
    · rcases e19 G with r1_11|b1_11
      · rcases e33 G with r3_9|b3_9
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 57176056334625 0 1 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 6895436378625 0 2 3 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 58780989557025 0 1 11 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 111274171572480 2 3 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
                · exact Or.inr (fast10 75868285864225 0 1 5 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 59954857773345 0 1 11 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 57176047978785 0 1 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e57 G with r8_11|b8_11
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 52793829656865 0 1 11 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 58293034156065 0 1 11 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 73688863410465 0 1 10 11 8 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 59671993911585 0 1 11 9 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e40 G with r4_10|b4_10
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 3741056239905 0 1 10 4 5 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 73688894867745 0 1 10 11 8 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 60492013930785 0 1 11 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 92865917290785 0 1 4 10 11 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 132240264855585 0 1 4 9 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 95685835948065 0 1 4 5 11 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_8 G r8_11) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 92387011660065 0 1 4 10 11 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 76555798734625 0 1 5 11 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 130294966408225 0 1 5 2 3 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 130330793301025 0 1 4 2 3 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e15 G with r1_7|b1_7
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 4987353956385 0 1 7 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 131980922479905 0 1 7 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 92866722400545 0 1 7 10 11 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 111740171087905 0 1 5 4 10 11 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 167813774263585 0 1 7 3 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149095498273825 0 1 5 2 3 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 167814693409825 0 1 5 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 59671993911585 0 1 11 9 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (fast10 74036657354785 0 1 10 11 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · rcases e46 G with r5_10|b5_10
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 60473213290785 0 1 11 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 149159922656545 0 1 5 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · rcases e2 G with r0_4|b0_4
                  · rcases e15 G with r1_7|b1_7
                    · rcases e55 G with r7_11|b7_11
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 70876448489505 0 1 7 11 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 75867242456865 0 1 7 11 10 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 149159922656545 0 1 5 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 141465220310305 0 1 5 4 2 3 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 149160731164705 0 1 7 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 92865786714145 0 1 5 10 11 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_0 G b0_4))
      · rcases e46 G with r5_10|b5_10
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 5721037408545 0 1 9 8 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e8 G with r0_10|b0_10
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 10192066916865 0 2 3 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
              · rcases e29 G with r3_5|b3_5
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 9897873987105 0 1 4 5 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 6611371329825 0 1 8 6 7 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 10411039933185 0 6 2 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 10411038692865 0 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 150635077251585 0 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 10475530433025 0 2 3 5 4 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 151322170254625 0 1 5 4 2 3 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 57863494531105 0 1 11 10 6 7 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 726696084865 0 6 7 3 2 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e52 G with r7_8|b7_8
                  · rcases e28 G with r3_4|b3_4
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 10340139282945 0 2 3 4 5 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 9908565533985 0 1 8 6 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 6629438534145 0 2 3 4 5 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 290352170785 0 1 8 9 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 5525345601825 0 1 4 5 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 10120394637825 0 2 9 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 75879328188705 0 1 8 11 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 167568204890625 0 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 10330529268225 0 2 6 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 167125859054625 0 1 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 166061494566945 0 1 7 6 4 5 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 167497080779265 0 2 3 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 167497083060225 0 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                              · exact Or.inr (fast10 507689654305 0 1 7 6 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 162729172611585 0 2 3 10 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 53466055931425 0 1 11 5 4 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                        · rcases e55 G with r7_11|b7_11
                                          · rcases e3 G with r0_5|b0_5
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 167140069343745 0 2 8 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 57900460890145 0 1 11 10 3 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 57864098371105 0 1 11 10 3 2 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                            · exact Or.inr (fast10 289468413985 0 1 8 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 130431865541665 0 1 4 2 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 57863503900705 0 1 11 10 6 7 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 4421259375105 0 2 3 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 113272296605985 0 1 6 7 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 507941312545 0 1 6 7 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 109148162760960 2 3 10 9 8 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
                                        · exact Or.inr (fast10 186368949179425 0 1 4 2 3 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 176211327741985 0 1 8 9 6 7 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186259850167585 0 1 5 4 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e34 G with r3_10|b3_10
                            · rcases e49 G with r6_9|b6_9
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 7697460463905 0 1 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 7709540059425 0 1 8 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 92940558938625 0 2 3 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 726694004545 0 6 7 1 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 141465220310305 0 1 5 4 2 3 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 176512001332240 1 5 4 2 3 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_1 G b1_11))
                            · exact Or.inr (fast10 149159922656545 0 1 5 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 149161362276385 0 1 4 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 94560017647905 0 1 4 5 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e30 G with r3_6|b3_6
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 4411054524705 0 1 8 10 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 115450138079745 0 2 3 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 57902601958945 0 1 11 10 4 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73667402172705 0 1 10 11 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 169769322107920 1 5 4 2 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 728117830945 0 1 5 4 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 186188845695760 1 4 2 3 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 53504559642145 0 1 11 5 4 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 169475122283905 0 9 8 3 2 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 57900459788065 0 1 11 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 727832626465 0 1 5 4 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e19 G with r1_11|b1_11
    · rcases e59 G with r9_11|b9_11
      · rcases e22 G with r2_6|b2_6
        · rcases e41 G with r4_11|b4_11
          · rcases e29 G with r3_5|b3_5
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 223429953825 0 1 9 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 53219079489825 0 1 11 4 5 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158909600182785 0 2 3 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 186025775560225 0 1 9 5 4 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 53283448457505 0 1 11 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e14 G with r1_6|b1_6
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 105913944344865 0 1 6 8 9 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 113610525280545 0 1 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 123580228042785 0 1 6 7 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 105913952700705 0 1 6 8 9 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74038659516705 0 1 10 11 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 57610409609505 0 1 11 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · exact Or.inr (fast10 3668986918945 0 1 10 7 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 8424581784865 0 1 5 4 2 3 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 53073051846945 0 1 11 9 8 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                  · exact Or.inr (fast10 726982415905 0 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 95285731950625 0 1 5 4 11 10 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 727832626465 0 1 5 4 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 167814844671265 0 1 5 4 2 3 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
    · rcases e45 G with r5_9|b5_9
      · rcases e8 G with r0_10|b0_10
        · rcases e22 G with r2_6|b2_6
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 150993927340545 0 2 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
            · exact Or.inr (fast10 95285731950625 0 1 5 4 11 10 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 727832626465 0 1 5 4 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 169475122283905 0 9 8 3 2 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 57863151576865 0 1 11 10 7 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))

theorem b910_127 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (b0_9 : G.blue 0 9) (b2_4 : G.blue 2 4) (r6_8 : G.red 6 8) (b6_11 : G.blue 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e8 G with r0_10|b0_10
    · rcases e32 G with r3_8|b3_8
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 151139986440705 0 2 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e58 G with r9_10|b9_10
          · rcases e15 G with r1_7|b1_7
            · rcases e57 G with r8_11|b8_11
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 9930843451425 0 1 7 6 4 5 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 r8_10 (r10_0 G r0_10))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 133076145733665 0 1 7 6 4 5 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 111356422424865 0 1 7 9 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 132376059447585 0 1 7 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · exact Or.inr (fast10 130432120145185 0 1 5 3 2 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 141465069048865 0 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · rcases e46 G with r5_10|b5_10
              · rcases e57 G with r8_11|b8_11
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 5939944196385 0 1 4 5 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 5787877843200 2 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 6960397627905 0 2 3 8 9 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 6627190409505 0 1 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e34 G with r3_10|b3_10
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 6958005891585 0 2 3 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 7709540059425 0 1 8 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 726696084865 0 6 7 3 2 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 148436909516065 0 1 4 5 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 726982415905 0 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 10192066916865 0 2 3 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 93048151447585 0 1 4 10 11 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 141465069048865 0 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · rcases e2 G with r0_4|b0_4
                · rcases e33 G with r3_9|b3_9
                  · rcases e57 G with r8_11|b8_11
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 105915907387905 0 2 3 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 10476549465345 0 4 6 7 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 111355626074625 0 2 3 9 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 73697478661665 0 1 10 11 3 2 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                                · exact Or.inr (fast10 113976360850465 0 1 7 2 3 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 74394831423265 0 1 10 11 6 7 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 93086439995425 0 1 5 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 141465069048865 0 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 95246074550305 0 1 7 6 11 10 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 92360960280865 0 1 5 10 11 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
          · exact Or.inr (fast10 151322018993185 0 1 5 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
      · rcases e46 G with r5_10|b5_10
        · rcases e41 G with r4_11|b4_11
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 115964989734945 0 1 7 6 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e26 G with r2_10|b2_10
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 9019522943265 0 1 9 8 6 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e47 G with r5_11|b5_11
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 10192066916865 0 2 3 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 115964709699585 0 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 115964172828705 0 1 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 726442346305 0 7 6 1 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 148436908533025 0 1 5 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 71095186523920 1 7 6 11 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 95284721911585 0 1 7 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 88688762847265 0 1 5 4 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 93086809096225 0 1 5 10 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 169326807377185 0 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 159018885866785 0 1 5 4 2 3 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_0 G b0_9))

theorem b910_128 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 74320205709345 0 1 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e33 G with r3_9|b3_9
    · exact Or.inl (fast9 74285838665505 0 1 10 11 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
    · rcases e9 G with r0_11|b0_11
      · rcases e32 G with r3_8|b3_8
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 3951374464545 0 1 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e4 G with r0_6|b0_6
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 73668981426465 0 1 10 11 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 53429431268865 0 6 11 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e14 G with r1_6|b1_6
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 76308734314785 0 1 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 442437503265 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 71021629896225 0 1 6 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 74320198006305 0 1 10 11 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 111276605251840 2 3 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 93011845346865 0 6 1 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 130105836869665 0 1 5 8 9 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 74320114447905 0 1 10 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 76375694475280 1 5 4 11 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_1 G b1_6))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 167276091688305 0 9 8 3 2 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_1 G r1_4) r1_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 6006952394785 0 1 4 5 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 73668981426465 0 1 10 11 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e41 G with r4_11|b4_11
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 74322094129185 0 1 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e27 G with r2_11|b2_11
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 74288019670305 0 1 10 11 2 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 74320231925025 0 1 10 11 2 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 73667370715425 0 1 10 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 74285863863585 0 1 10 11 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 74320215213345 0 1 10 11 2 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 74320215082785 0 1 10 11 4 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 73668722399265 0 1 10 11 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 74287197653025 0 1 10 11 7 6 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 573213813025 0 1 5 4 8 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 111053225009985 0 3 2 1 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 126446391854625 0 1 10 5 4 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 150931435958800 1 2 3 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_1 G b1_5))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 73667370719265 0 1 10 11 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 167570836575265 0 1 5 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 161630227072545 0 1 10 5 4 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 129765997848865 0 1 5 4 8 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 93013543002145 0 1 5 10 11 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 131964484233505 0 1 5 4 8 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 73669829678625 0 1 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e6 G with r0_8|b0_8
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 91262015534625 0 1 10 4 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 129744922555425 0 1 3 2 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 109504491685665 0 1 10 4 5 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 126446387741985 0 1 10 3 2 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e17 G with r1_9|b1_9
                                                · exact Or.inl (fast9 95146414899825 0 2 4 5 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                · exact Or.inr (fast10 132668119344400 1 5 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                            · exact Or.inr (fast10 11585509672225 0 1 5 3 2 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 167569568834320 1 3 2 6 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_1 G b1_5))
                                  · exact Or.inr (fast10 57765068611840 2 3 11 10 4 5 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6))
                                · exact Or.inr (fast10 150677203482145 0 1 5 7 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · exact Or.inr (fast10 57748425744640 2 3 11 10 8 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 74320114570785 0 1 10 11 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 111070692800545 0 1 5 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 436630485025 0 1 5 4 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e5 G with r0_7|b0_7
                  · rcases e14 G with r1_6|b1_6
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 73667370715425 0 1 10 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 76484828489505 0 1 6 11 10 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 74320198371105 0 1 10 11 6 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 73669829555745 0 1 10 11 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 111639672586305 0 7 6 1 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 150677203478305 0 1 5 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 94560550400625 0 2 3 4 11 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 186334308409600 2 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 73667369736225 0 1 10 11 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 148803440388385 0 1 5 4 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 186333739229440 2 3 7 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 76519731298305 0 7 6 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 111070440294160 1 5 4 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                      · exact Or.inr (fast10 74185260950800 1 5 10 11 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e30 G with r3_6|b3_6
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 3951437501985 0 1 10 6 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 131961413719585 0 1 5 8 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 111070692804385 0 1 5 8 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 129766534715425 0 1 5 4 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
            · rcases e5 G with r0_7|b0_7
              · rcases e22 G with r2_6|b2_6
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 167126354912625 0 7 6 4 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 73669834835745 0 1 10 11 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 3782125880865 0 1 10 5 4 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 74285847086625 0 1 10 11 6 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 74255773861665 0 1 10 11 6 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 130396616393505 0 1 2 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 3952528000545 0 1 10 7 6 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 167127752639265 0 1 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 150677207068705 0 1 3 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 150677391622945 0 1 2 3 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 111713181970465 0 1 3 7 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 111070446825505 0 1 3 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 167126647571745 0 1 7 6 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 167127464215665 0 5 4 2 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 148803448026145 0 1 3 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 8068540675105 0 1 3 2 9 8 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 130041419146000 1 3 2 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_1 G b1_7))
                    · exact Or.inr (fast10 148804320436240 1 3 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                · exact Or.inr (fast10 111276605251840 2 3 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 95140508373025 0 1 5 4 11 10 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_0 G b0_7))
      · rcases e37 G with r4_7|b4_7
        · rcases e42 G with r5_6|b5_6
          · rcases e50 G with r6_10|b6_10
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 74320204726305 0 1 10 11 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 3951442659105 0 1 10 6 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e54 G with r7_10|b7_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 130395295384065 0 2 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 652889912865 0 1 6 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 129743764883745 0 1 6 4 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 7698246895905 0 1 6 5 4 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 3918174554145 0 1 10 7 6 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 186251260233505 0 1 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186195425650465 0 1 5 4 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 108852816644385 0 1 10 7 6 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · exact Or.inr (fast10 175953059272225 0 1 6 7 3 2 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 185841090852385 0 1 5 4 8 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186180258783265 0 1 5 8 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186334273626145 0 1 5 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186334206779425 0 1 5 4 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_129 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_10 : G.blue 1 10) (r7_8 : G.red 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (fast9 93013791486465 0 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e47 G with r5_11|b5_11
    · exact Or.inl (fast9 88615749353985 0 2 4 5 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e25 G with r2_9|b2_9
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 93013794750720 2 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e39 G with r4_9|b4_9
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 53284774086945 0 1 11 6 7 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150931173999105 0 2 4 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e4 G with r0_6|b0_6
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 654815081505 0 1 3 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 93013791670785 0 2 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 148640383698465 0 1 9 5 4 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 238521967905 0 1 9 4 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 434923637025 0 1 6 7 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 238528300065 0 1 9 2 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 158701059244545 0 2 4 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 183619575895585 0 1 6 7 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 11365616545825 0 1 6 7 9 8 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 224789006625 0 1 9 8 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 646263866145 0 1 2 4 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 298090758945 0 1 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 641678721825 0 1 2 3 8 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 70950259852065 0 1 2 11 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 57198102863905 0 1 11 10 8 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 76375952207905 0 1 3 11 10 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 11584976995105 0 1 2 3 7 6 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 63773411464225 0 1 11 2 3 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11503089037345 0 1 3 7 6 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e42 G with r5_6|b5_6
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 361742403105 0 1 7 8 9 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 57794530640385 0 2 11 10 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
                                    · rcases e2 G with r0_4|b0_4
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 57544098251265 0 2 11 10 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 637105877505 0 2 3 8 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
                                          · rcases e22 G with r2_6|b2_6
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 88615748240385 0 4 5 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 57756120318465 0 2 11 10 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 5124489840400 1 7 6 10 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                                            · exact Or.inr (fast10 5125341153040 1 5 4 10 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 637105877505 0 2 3 8 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 148659028774945 0 1 9 8 3 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 645662257665 0 2 3 6 7 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 134141300004385 0 1 7 6 3 2 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 95284395193360 1 7 3 2 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 641678721825 0 1 2 3 8 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 9523106886160 1 2 3 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 11220191629345 0 1 9 8 3 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 11220158083105 0 1 9 8 6 7 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 444684502305 0 1 4 5 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 11585258017825 0 1 5 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11585259261985 0 1 4 5 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e21 G with r2_5|b2_5
                  · rcases e33 G with r3_9|b3_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 93013791670785 0 2 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 632518248225 0 1 8 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 158701057163520 2 5 4 3 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11))
                            · exact Or.inr (fast10 92374452109345 0 1 8 10 11 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 111053261539105 0 1 5 4 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 76375695327265 0 1 5 11 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 632518248225 0 1 8 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 76375695327265 0 1 5 11 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 92374451652385 0 1 8 10 11 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e14 G with r1_6|b1_6
            · rcases e1 G with r0_3|b0_3
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 506862016545 0 1 6 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                · rcases e27 G with r2_11|b2_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 93013791670785 0 2 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 442437507105 0 1 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 652890892065 0 1 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 132582469535265 0 1 6 7 8 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 53431373202465 0 1 11 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 434925733665 0 1 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 111704633509665 0 1 6 7 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 31731259425 0 1 6 4 5 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e10 G with r1_2|b1_2
                                          · rcases e32 G with r3_8|b3_8
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 150656295912225 0 1 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e15 G with r1_7|b1_7
                                                · exact Or.inl (fast9 653707802145 0 1 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e21 G with r2_5|b2_5
                                                  · exact Or.inl (fast9 36344009505 0 1 2 5 4 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 11584338871585 0 1 7 3 2 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 57755778506785 0 1 11 10 7 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 7178243621665 0 1 2 3 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 3879809400865 0 1 10 3 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 8068535713825 0 1 5 4 9 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e9 G with r0_11|b0_11
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 167423848227585 0 3 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 11293769823760 1 5 4 9 8 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_1 G b1_10))
                          · exact Or.inr (fast10 186186835724065 0 1 5 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 371954321185 0 1 5 4 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 654820254465 0 3 2 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 186333739229440 2 3 7 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e27 G with r2_11|b2_11
                · rcases e42 G with r5_6|b5_6
                  · rcases e24 G with r2_8|b2_8
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 111703560029985 0 1 6 4 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 151068008777505 0 1 6 7 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 132559925478945 0 1 6 5 4 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 111704633509665 0 1 6 7 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 632524572705 0 1 8 7 6 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 132231580721185 0 1 8 9 4 5 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_0 G b0_3))
                            · exact Or.inr (fast10 11366751834145 0 1 5 4 9 8 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 74182680815905 0 1 10 11 5 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 3661870047265 0 1 10 8 9 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                · exact Or.inr (fast10 148803440388385 0 1 5 4 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · rcases e3 G with r0_5|b0_5
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 88615747257345 0 5 4 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e16 G with r1_8|b1_8
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 298090767105 0 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 148803440388385 0 1 5 4 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 106215387972880 1 6 7 3 2 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 7178025521185 0 1 6 7 3 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · rcases e14 G with r1_6|b1_6
        · rcases e38 G with r4_8|b4_8
          · rcases e5 G with r0_7|b0_7
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 75903135055905 0 1 6 11 10 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_0 G r0_7))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 71021630019105 0 1 6 11 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e37 G with r4_7|b4_7
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 517862614305 0 1 6 4 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 76308734806305 0 1 6 11 10 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 652890035745 0 1 6 5 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 36830541345 0 1 6 5 4 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 654815081505 0 1 3 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 76519188137505 0 1 6 11 10 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_2 G r2_10) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 95212764659745 0 1 6 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 654820258305 0 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e15 G with r1_7|b1_7
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 361691089185 0 1 7 8 9 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 150651202240545 0 1 7 8 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 11478706181665 0 1 5 4 3 2 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 93013741535265 0 1 6 10 11 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_4 G r4_11) r4_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                              · exact Or.inr (fast10 9241312314640 1 5 4 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                          · exact Or.inr (fast10 167424110371600 1 3 2 9 8 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_1 G b1_5))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 654820254465 0 3 2 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 95146413958945 0 1 5 4 11 10 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                              · exact Or.inr (fast10 4834425079585 0 1 5 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 76519188137505 0 1 6 11 10 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_2 G r2_10) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150785111818305 0 9 8 1 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 11584939255585 0 1 5 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 132668122865920 2 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                          · exact Or.inr (fast10 169541275505680 1 8 9 2 3 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_1 G b1_10))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e16 G with r1_8|b1_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 434923637025 0 1 6 7 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 14052517665 0 1 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 3661470725665 0 1 10 8 9 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169541158523920 1 8 9 2 3 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 11584686745360 1 5 4 7 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_1 G b1_10))
            · exact Or.inr (fast10 76375795996705 0 1 5 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
          · rcases e1 G with r0_3|b0_3
            · rcases e9 G with r0_11|b0_11
              · rcases e50 G with r6_10|b6_10
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 22605699105 0 1 6 7 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 75866359437345 0 1 6 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 434923637025 0 1 6 7 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 75867208783905 0 1 7 11 10 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 169687717738000 1 5 4 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 169694703596560 1 7 3 2 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 11358194333200 1 5 4 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_1 G b1_10))
              · exact Or.inr (fast10 186251260233505 0 1 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 74247105325345 0 1 10 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 57610982164240 1 5 11 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))

theorem b910_130 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (_b1_10 : G.blue 1 10) (b7_8 : G.blue 7 8) (r2_11 : G.red 2 11) (r5_8 : G.red 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e58 G with r9_10|b9_10
    · exact Or.inl (fast9 132560743368225 0 1 7 6 4 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 148434948786465 0 1 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 653707802145 0 1 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 88614645399585 0 1 7 6 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 71021670826785 0 1 2 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 148868946276880 1 2 3 7 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
  · rcases e35 G with r3_11|b3_11
    · exact Or.inl (fast9 71021670838785 0 2 3 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e4 G with r0_6|b0_6
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 148868016833025 0 2 4 5 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 53429434471425 0 6 11 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 71022174143745 0 7 6 11 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 113840795963425 0 1 5 4 3 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
      · rcases e28 G with r3_4|b3_4
        · rcases e45 G with r5_9|b5_9
          · rcases e38 G with r4_8|b4_8
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 70987278673185 0 1 6 11 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 70987815544065 0 7 6 11 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 158765483761920 2 3 4 5 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_2 G r2_11))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 53429400917025 0 1 11 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 76519195410945 0 2 6 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 74320205709825 0 2 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 59956032193825 0 1 11 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 113905267397665 0 1 6 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
            · exact Or.inr (fast10 129766434045985 0 1 5 4 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 130041311690785 0 1 5 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 113286644518945 0 1 5 4 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))

theorem b910_131 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_10 : G.blue 1 10) (b7_8 : G.blue 7 8) (r2_11 : G.red 2 11) (b5_8 : G.blue 5 8) (r0_6 : G.red 0 6) (r5_9 : G.red 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · exact Or.inl (fast9 141025407797025 0 1 8 9 5 4 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
  · rcases e34 G with r3_10|b3_10
    · exact Or.inl (fast9 92977561547265 0 2 3 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
    · rcases e54 G with r7_10|b7_10
      · exact Or.inl (fast9 57794531623425 0 2 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
      · rcases e9 G with r0_11|b0_11
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 158690592633345 0 2 3 8 9 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
          · rcases e25 G with r2_9|b2_9
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 158811589773345 0 1 7 6 4 5 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_0 G r0_11))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 158673412764705 0 1 3 2 9 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                · rcases e23 G with r2_7|b2_7
                  · rcases e41 G with r4_11|b4_11
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 88550220890625 0 2 7 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 95177356542465 0 2 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 106172439286785 0 6 7 2 3 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 158742049473825 0 1 6 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 113293781389345 0 1 6 7 3 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 111096177651745 0 1 5 4 10 11 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e49 G with r6_9|b6_9
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 130360987099905 0 3 2 4 5 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 589575889665 0 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 167538207236865 0 3 2 4 5 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 129786489352225 0 1 3 7 6 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 169695038152720 1 3 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 167495256441345 0 2 4 5 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 94598923067425 0 1 5 4 11 10 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_0 G b0_3))
                        · exact Or.inr (fast10 94598671409185 0 1 5 4 11 10 7 6 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_3 G b3_8) (b3_0 G b0_3))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e50 G with r6_10|b6_10
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 76484887130625 0 2 3 11 10 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 167333658427905 0 2 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 57763106783745 0 2 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 150677388293665 0 1 5 4 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 141180026499585 0 2 3 4 5 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e1 G with r0_3|b0_3
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 436097790465 0 2 3 4 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 158744010043905 0 2 3 4 5 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 148709104296705 0 3 2 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 132311847346960 1 3 2 7 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                                  · exact Or.inr (fast10 7732394079265 0 1 3 2 7 6 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 94577447971105 0 1 5 8 11 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 129777900528400 1 3 2 7 6 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e6 G with r0_8|b0_8
                            · rcases e19 G with r1_11|b1_11
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 53395142956065 0 1 11 2 3 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 53364976280865 0 1 11 4 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 53122712405025 0 1 11 2 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 53364976403745 0 1 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 131957120131105 0 1 8 5 4 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 9459248350480 1 5 4 3 2 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 185828071724560 1 8 5 4 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 9940571018785 0 1 5 4 3 2 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
                          · exact Or.inr (fast10 130331950719760 1 3 2 7 6 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_1 G b1_5))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 158691045607425 0 7 6 8 9 5 4 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 94590752557345 0 1 5 4 11 10 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 169351725982480 1 3 2 7 6 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
            · rcases e37 G with r4_7|b4_7
              · rcases e14 G with r1_6|b1_6
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 141179925825825 0 1 6 4 5 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 70987278673185 0 1 6 11 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 92977511204385 0 1 6 10 11 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 11439798699280 1 5 4 3 2 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_1 G b1_10))
                · rcases e40 G with r4_10|b4_10
                  · rcases e28 G with r3_4|b3_4
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 158619456111105 0 2 8 9 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 158772195766785 0 2 3 4 5 9 8 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_0 G r0_11))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 70988922827265 0 2 3 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 132231743956240 1 5 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 9241060656400 1 5 4 3 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                  · exact Or.inr (fast10 4916028593680 1 5 4 10 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
              · rcases e30 G with r3_6|b3_6
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53395142956065 0 1 11 2 3 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 186333937227280 1 5 4 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 11584686745360 1 5 4 7 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_1 G b1_10))
        · rcases e28 G with r3_4|b3_4
          · rcases e37 G with r4_7|b4_7
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 148846543122945 0 2 3 4 5 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 70987278673185 0 1 6 11 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e24 G with r2_8|b2_8
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 653679421185 0 6 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 186398416064545 0 1 6 7 3 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186398409774625 0 1 6 7 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e24 G with r2_8|b2_8
              · rcases e10 G with r1_2|b1_2
                · rcases e33 G with r3_9|b3_9
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 148434227381025 0 1 2 3 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 653707798305 0 1 7 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 92977561535265 0 1 2 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 185831965161505 0 1 8 5 4 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186334206779425 0 1 5 4 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185853174760225 0 1 2 3 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185853170444065 0 1 5 4 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e58 G with r9_10|b9_10
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 148846442449185 0 1 6 4 5 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
              · exact Or.inr (fast10 185852956659745 0 1 6 7 3 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186398899720225 0 1 5 4 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_132 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_10 : G.blue 1 10) (b7_8 : G.blue 7 8) (r2_11 : G.red 2 11) (b5_8 : G.blue 5 8) (r0_6 : G.red 0 6) (b5_9 : G.blue 5 9) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e54 G with r7_10|b7_10
    · exact Or.inl (fast9 57828882973185 0 2 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 88613866390305 0 1 2 3 11 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e30 G with r3_6|b3_6
        · rcases e41 G with r4_11|b4_11
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 653707925025 0 1 7 6 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 111703577014785 0 2 3 6 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e59 G with r9_11|b9_11
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 654251078145 0 2 3 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 105914044745505 0 1 4 8 9 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 7178058084880 1 2 3 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4))
                · exact Or.inr (fast10 130331950723600 1 2 3 7 6 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_1 G b1_5))
          · exact Or.inr (fast10 169759663993360 1 2 3 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 71023022518785 0 2 3 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
          · exact Or.inr (fast10 113903952474640 1 2 3 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))
  · rcases e26 G with r2_10|b2_10
    · rcases e15 G with r1_7|b1_7
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 140738449208865 0 1 7 5 4 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_0 G r0_6))
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 148434942531105 0 1 7 6 4 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 141356836419105 0 1 7 6 4 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
            · exact Or.inr (fast10 74039071055905 0 1 10 11 9 8 4 5 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_0 G b0_3))
      · rcases e25 G with r2_9|b2_9
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 111669187672065 0 6 4 5 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e10 G with r1_2|b1_2
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 92359135617825 0 1 2 10 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e59 G with r9_11|b9_11
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 141357697205025 0 1 2 4 5 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 88248844576545 0 1 8 9 11 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 149054239802145 0 1 2 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 105914020922145 0 1 2 8 9 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 88581670847265 0 1 2 3 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 105916444115745 0 1 2 8 9 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 53429466892065 0 1 11 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 149052583011585 0 6 4 5 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 57830130798625 0 1 11 10 3 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 76519171122945 0 6 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 88613815871265 0 1 6 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 8067083176225 0 1 6 7 9 8 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e49 G with r6_9|b6_9
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 123763916236065 0 1 4 5 2 3 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 148434174972705 0 1 2 5 4 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 76521127739425 0 1 4 11 10 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 132231579738145 0 1 8 9 5 4 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_0 G b0_3))
                                · exact Or.inr (fast10 151003343552545 0 1 7 6 9 8 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 151139949741345 0 1 6 4 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 111704644452385 0 1 6 7 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 169338757207585 0 1 8 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 151003343552545 0 1 7 6 9 8 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e55 G with r7_11|b7_11
                            · rcases e2 G with r0_4|b0_4
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 123579228832545 0 1 2 3 8 9 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 88615493321505 0 1 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 88581134107425 0 1 2 3 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 3879440307745 0 1 10 7 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 3879439324705 0 1 10 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 92359104160545 0 1 2 10 11 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 169344237790480 1 5 4 8 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 73702992078625 0 1 10 11 7 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 185841090852385 0 1 5 4 8 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e21 G with r2_5|b2_5
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 123798242525985 0 1 2 5 4 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150633685743105 0 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 169905422221345 0 1 7 3 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169905153782800 1 7 3 2 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 74039339487265 0 1 10 11 9 8 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_0 G b0_7))
            · rcases e55 G with r7_11|b7_11
              · rcases e49 G with r6_9|b6_9
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 106173607138305 0 5 4 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 123433216664865 0 1 8 9 2 3 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 106173605041185 0 1 4 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 76519171126785 0 6 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 123763918451745 0 1 3 2 4 5 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 71021702296065 0 2 3 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 53326469490465 0 1 11 5 4 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e54 G with r7_10|b7_10
                                          · exact Or.inl (fast9 59994116474145 0 1 11 3 2 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 11440053563920 1 2 3 4 5 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_1 G b1_10))
                                        · exact Or.inr (fast10 150664611119905 0 1 2 3 7 6 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 185844401386000 1 2 3 7 6 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 7732395066145 0 1 2 3 7 6 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150783484327425 0 9 8 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 169351911523105 0 1 2 3 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 167157285536545 0 1 2 3 7 6 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                    · exact Or.inr (fast10 148461192823585 0 1 2 3 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 11438665511440 1 2 3 7 6 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_1 G b1_10))
              · rcases e3 G with r0_5|b0_5
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 95176544716545 0 5 4 6 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 167424812266000 1 2 3 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                · exact Or.inr (fast10 113285410669345 0 1 2 3 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · rcases e47 G with r5_11|b5_11
          · rcases e55 G with r7_11|b7_11
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 88613803226625 0 6 4 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 71021702296065 0 2 3 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e1 G with r0_3|b0_3
                  · rcases e50 G with r6_10|b6_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 96757178656545 0 1 4 5 11 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 113252253311745 0 3 2 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 380796892705 0 1 4 5 9 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 11358194333200 1 5 4 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_1 G b1_10))
                  · exact Or.inr (fast10 572110842145 0 1 7 6 8 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 169687717738000 1 5 4 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 169694703596560 1 7 3 2 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e48 G with r6_8|b6_8
      · rcases e2 G with r0_4|b0_4
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 76308818768385 0 2 3 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e14 G with r1_6|b1_6
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 129742427949345 0 1 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 111051799099425 0 1 6 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 105913944471585 0 1 6 8 9 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 106206071051265 0 5 4 2 3 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 654563230545 0 4 2 3 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 111566081569825 0 1 3 2 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 7113282241825 0 1 7 3 2 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 6960433039120 1 5 4 8 9 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 3879976195105 0 1 10 2 3 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · rcases e3 G with r0_5|b0_5
        · rcases e59 G with r9_11|b9_11
          · rcases e19 G with r1_11|b1_11
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 53429460629025 0 1 11 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e5 G with r0_7|b0_7
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 106036705055745 0 5 4 2 3 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 11357875570960 1 5 4 8 9 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_1 G b1_10))
                · rcases e28 G with r3_4|b3_4
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 53397298762785 0 1 11 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 57176048040225 0 1 11 10 7 6 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 105553998665505 0 1 7 6 3 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_2 G r2_11) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 52777725749025 0 1 11 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 167149930047265 0 1 5 4 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 10267659630625 0 1 5 4 9 8 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_0 G b0_7))
                      · exact Or.inr (fast10 6621383395105 0 1 5 4 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 7733779912225 0 1 5 4 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 185836341786640 1 5 4 8 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 169896901484800 2 3 7 6 8 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_2 G b2_10))
        · exact Or.inr (fast10 3334633772065 0 1 10 2 3 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))

theorem b910_133 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_10 : G.blue 1 10) (b7_8 : G.blue 7 8) (r2_11 : G.red 2 11) (b5_8 : G.blue 5 8) (_r0_6 : G.red 0 6) (b5_9 : G.blue 5 9) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e5 G with r0_7|b0_7
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 88613832586785 0 1 4 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e46 G with r5_10|b5_10
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 111053228934945 0 1 4 5 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
          · exact Or.inr (fast10 169549573949200 1 5 9 8 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · rcases e49 G with r6_9|b6_9
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 129744922432545 0 1 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · rcases e39 G with r4_9|b4_9
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 123147856860705 0 1 4 5 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 88470286697505 0 1 4 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 95041586660385 0 1 4 2 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 95178488742945 0 1 4 2 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 130017300682785 0 1 6 9 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e10 G with r1_2|b1_2
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 106141649732385 0 1 2 4 5 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 590144078625 0 1 2 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 88550213617185 0 1 7 6 11 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 123444205389345 0 1 4 9 8 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e2 G with r0_4|b0_4
                                            · rcases e8 G with r0_10|b0_10
                                              · rcases e30 G with r3_6|b3_6
                                                · exact Or.inl (fast9 150908055021345 0 1 4 9 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 4770251376400 1 5 4 10 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
                                              · exact Or.inr (fast10 11502736721185 0 1 7 3 2 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 150929449580065 0 1 5 9 8 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 4770251372560 1 5 4 10 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 95146528146465 0 1 4 2 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 130396375233040 1 2 3 7 6 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 123441755953185 0 1 4 9 8 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 111095925993505 0 1 5 4 10 11 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 9459500860705 0 1 5 3 2 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e21 G with r2_5|b2_5
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 151045531837185 0 3 2 5 4 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 169841317138465 0 1 6 7 3 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 95075981869840 1 5 2 3 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                          · exact Or.inr (fast10 9304033349665 0 1 6 7 3 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 95210952655905 0 1 4 2 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 111670022637345 0 1 7 6 10 11 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 167560438915105 0 1 7 6 8 9 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (fast10 167423851405345 0 1 5 9 8 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
              · rcases e8 G with r0_10|b0_10
                · rcases e23 G with r2_7|b2_7
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 620492969505 0 1 4 5 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 150634789799745 0 5 4 1 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 130041310838800 1 5 4 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_1 G b1_6))
                      · exact Or.inr (fast10 74248721354785 0 1 10 11 3 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 169622756362000 1 5 4 9 8 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 169696040353825 0 1 5 4 9 8 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e38 G with r4_8|b4_8
            · rcases e23 G with r2_7|b2_7
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 132561313661985 0 1 4 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150785145177345 0 9 8 4 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 169687550820385 0 1 5 8 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169614250116880 1 5 8 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
            · exact Or.inr (fast10 169687549968400 1 5 4 8 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e21 G with r2_5|b2_5
      · rcases e23 G with r2_7|b2_7
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 132561313661985 0 1 4 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
          · rcases e28 G with r3_4|b3_4
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 654563296545 0 1 4 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e39 G with r4_9|b4_9
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 123799580378145 0 1 4 2 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 654244541985 0 1 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 113869331104545 0 1 2 7 6 11 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 95076231430945 0 1 2 3 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 111087872929825 0 1 5 4 10 11 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 113548737943585 0 1 5 9 8 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 148806124736545 0 1 5 4 9 8 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 113840795963425 0 1 5 4 3 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
        · exact Or.inr (fast10 130041412356385 0 1 5 9 8 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
      · exact Or.inr (fast10 74258381297185 0 1 10 11 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
  · rcases e48 G with r6_8|b6_8
    · rcases e8 G with r0_10|b0_10
      · rcases e23 G with r2_7|b2_7
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 111703631266305 0 2 4 5 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e14 G with r1_6|b1_6
            · rcases e5 G with r0_7|b0_7
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 150633148868385 0 1 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 150993920616225 0 1 6 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 150783489607425 0 9 8 6 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 169833009414160 1 4 5 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 148806125719585 0 1 4 5 9 8 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 130041311821840 1 4 5 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 169622757345040 1 4 5 9 8 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 169696041336865 0 1 4 5 9 8 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 169623126442000 1 4 5 9 8 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))

theorem b910_134 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_10 : G.blue 1 10) (b7_8 : G.blue 7 8) (r2_11 : G.red 2 11) (b5_8 : G.blue 5 8) (b0_6 : G.blue 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e35 G with r3_11|b3_11
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 88580278478625 0 1 7 6 11 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
      · rcases e26 G with r2_10|b2_10
        · rcases e59 G with r9_11|b9_11
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 70988921844225 0 2 3 11 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 123433166145825 0 1 8 9 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e28 G with r3_4|b3_4
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 149053132527105 0 7 6 4 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 149052595656225 0 1 6 4 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 141356086735905 0 1 3 2 5 4 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 53397298762785 0 1 11 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 111671414895105 0 2 3 4 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 88551322763520 2 5 4 3 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                · exact Or.inr (fast10 6621137155105 0 1 3 2 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 149054239814145 0 2 3 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 95210835232545 0 1 4 3 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167276096943105 0 9 8 2 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186114663448705 0 6 7 9 8 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 88579515040545 0 1 2 3 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 8068536696865 0 1 4 5 9 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e55 G with r7_11|b7_11
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 70988671169025 0 2 3 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 6006956376865 0 1 2 3 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 92875993526800 1 2 3 10 11 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4))
                                        · exact Or.inr (fast10 111053266961185 0 1 2 3 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 436379813665 0 1 4 5 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e40 G with r4_10|b4_10
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 111703627149825 0 2 3 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 111703512871425 0 2 5 4 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 123798143845665 0 1 4 3 2 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 149052551546145 0 1 4 3 2 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 113273764590625 0 1 3 2 8 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
                                        · rcases e45 G with r5_9|b5_9
                                          · rcases e55 G with r7_11|b7_11
                                            · exact Or.inl (fast9 70988671169025 0 2 3 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 92977561547265 0 2 3 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 167149931034145 0 1 4 5 8 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 371955304225 0 1 4 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 129766439007265 0 1 3 2 8 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 6621137155105 0 1 3 2 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 129766541243425 0 1 3 2 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 53397298762785 0 1 11 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 57827440157985 0 1 11 10 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 3318305097505 0 1 10 8 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 57198669498145 0 1 11 10 8 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e23 G with r2_7|b2_7
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53396762019105 0 1 11 3 2 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 57198669955105 0 1 11 10 8 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 3318304110625 0 1 10 8 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e24 G with r2_8|b2_8
            · rcases e2 G with r0_4|b0_4
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 70988921844225 0 2 3 11 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 95210838312705 0 4 5 3 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 74039237312545 0 1 10 11 9 8 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 111568657449025 0 4 5 1 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 74039229974305 0 1 10 11 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e45 G with r5_9|b5_9
          · rcases e57 G with r8_11|b8_11
            · rcases e28 G with r3_4|b3_4
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 123798187959585 0 1 6 4 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 123517219910145 0 2 3 4 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 123514673924385 0 1 4 5 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 6621132719905 0 1 4 5 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 7733528253985 0 1 5 4 3 2 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 94577766729505 0 1 5 8 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 6896009381665 0 1 5 9 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e58 G with r9_10|b9_10
      · rcases e21 G with r2_5|b2_5
        · rcases e28 G with r3_4|b3_4
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 132560743368225 0 1 7 6 4 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
            · rcases e23 G with r2_7|b2_7
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 132561313661985 0 1 4 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                · exact Or.inr (fast10 129766435029025 0 1 4 5 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 111070441142305 0 1 5 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 113286644518945 0 1 5 4 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 113286644257825 0 1 5 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 130105736200225 0 1 5 8 9 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
  · rcases e29 G with r3_5|b3_5
    · rcases e59 G with r9_11|b9_11
      · rcases e55 G with r7_11|b7_11
        · exact Or.inl (fast9 141357947892225 0 2 3 5 4 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
        · exact Or.inr (fast10 148806024036385 0 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 113630241882145 0 1 5 4 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 3661903593505 0 1 10 8 9 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_135 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b1_10 : G.blue 1 10) (b7_8 : G.blue 7 8) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e45 G with r5_9|b5_9
  · rcases e38 G with r4_8|b4_8
    · rcases e4 G with r0_6|b0_6
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 92977561547265 0 2 3 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e42 G with r5_6|b5_6
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 71021669855745 0 2 3 11 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 443259816225 0 1 7 6 5 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e39 G with r4_9|b4_9
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 74320204726785 0 2 10 11 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 132559976804865 0 2 3 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 654534193665 0 2 3 5 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 369422207265 0 1 6 5 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 95075981866000 1 5 3 2 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 287869208865 0 1 8 9 5 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 132603896354320 1 5 4 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 130088523989505 0 2 4 5 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 131982737823265 0 1 5 4 3 2 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 113840794846480 1 5 4 3 2 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
                · exact Or.inr (fast10 169622756358160 1 5 4 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
          · rcases e33 G with r3_9|b3_9
            · rcases e6 G with r0_8|b0_8
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 589283292705 0 1 7 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 148709104300545 0 2 3 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e17 G with r1_9|b1_9
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 148640383698465 0 1 9 5 4 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 167331933603105 0 1 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 208464659745 0 1 9 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 246541731105 0 1 9 3 2 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_0 G r0_8))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167333910085665 0 1 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 158617571907105 0 1 8 9 3 2 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 r6_11 (r11_0 G r0_11))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 158535971599905 0 1 9 5 4 2 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 92404478866960 1 5 4 10 11 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_1 G b1_8))
                                  · exact Or.inr (fast10 184272154927360 2 3 7 6 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                          · exact Or.inr (fast10 148461252028705 0 1 5 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 93086976013840 1 5 4 10 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 183619319925025 0 1 7 6 5 4 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 150677455136545 0 1 5 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · exact Or.inr (fast10 169759708575760 1 5 6 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
      · rcases e29 G with r3_5|b3_5
        · rcases e40 G with r4_10|b4_10
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 619356452385 0 1 7 6 4 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 130360986120705 0 2 3 5 4 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 113903505786145 0 1 7 3 2 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
          · exact Or.inr (fast10 111053261539105 0 1 5 4 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 113286644253985 0 1 5 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · rcases e5 G with r0_7|b0_7
      · rcases e30 G with r3_6|b3_6
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150770652833025 0 9 5 4 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_0 G r0_10))
          · exact Or.inr (fast10 169347879565345 0 1 5 4 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169343415711760 1 5 4 8 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 129766534715425 0 1 5 4 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
  · rcases e8 G with r0_10|b0_10
    · rcases e48 G with r6_8|b6_8
      · rcases e39 G with r4_9|b4_9
        · rcases e30 G with r3_6|b3_6
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 10329472315905 0 2 3 6 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
            · rcases e12 G with r1_4|b1_4
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 106206068954145 0 1 4 2 3 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e5 G with r0_7|b0_7
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 150658980467745 0 1 4 2 3 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 150633151087905 0 1 6 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 652893111585 0 1 6 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 129744922432545 0 1 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 150663258657825 0 1 4 2 3 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 360835352865 0 1 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 653758063905 0 1 7 4 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 444931986465 0 1 4 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e2 G with r0_4|b0_4
                                            · rcases e1 G with r0_3|b0_3
                                              · exact Or.inl (fast9 151002577904385 0 3 2 4 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 148795658643745 0 1 7 8 9 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 106133752268065 0 1 7 3 2 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 113903348499745 0 1 7 3 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 151002577830945 0 1 4 2 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169841262810640 1 5 4 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 111070441146145 0 1 5 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 111276598527760 1 5 9 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                  · exact Or.inr (fast10 130041412360225 0 1 5 9 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 169622757341200 1 4 5 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 169549573945360 1 5 9 8 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 169622756358160 1 5 4 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 169549825603600 1 5 9 8 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
    · exact Or.inr (fast10 169622757210145 0 1 5 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_136 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · exact Or.inl (fast9 653707802145 0 1 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e21 G with r2_5|b2_5
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 507687274785 0 1 7 6 4 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
      · rcases e1 G with r0_3|b0_3
        · rcases e8 G with r0_10|b0_10
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 361589348385 0 1 7 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 619926987585 0 3 2 1 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 113285226115600 1 2 3 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
          · exact Or.inr (fast10 169348282212385 0 1 5 4 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 129766400499745 0 1 5 4 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
    · rcases e6 G with r0_8|b0_8
      · rcases e17 G with r1_9|b1_9
        · rcases e5 G with r0_7|b0_7
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 619926991425 0 2 3 1 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 619356452385 0 1 7 6 4 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
              · rcases e8 G with r0_10|b0_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 150633965778465 0 1 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 619356575265 0 1 7 6 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 10171293533985 0 1 7 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 150908781856545 0 1 7 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 150840416796705 0 1 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 150994682314785 0 1 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 344476588065 0 1 7 6 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 426367256865 0 1 8 7 6 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 151115008376865 0 1 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 6086848806945 0 1 7 6 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                            · exact Or.inr (fast10 149096939668240 1 5 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                          · exact Or.inr (fast10 146741856086305 0 1 5 4 10 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 148804320436240 1 3 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 151076347379745 0 1 7 6 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167341959086145 0 8 9 1 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 185853807711265 0 1 5 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151115008376865 0 1 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 132376322187280 1 3 6 7 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                                · exact Or.inr (fast10 70950270346000 1 3 2 11 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 150849284669505 0 8 9 1 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 148804572094480 1 3 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                · rcases e52 G with r7_8|b7_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 344476584225 0 1 7 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 619390129185 0 1 7 2 3 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 130331587925025 0 1 7 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 149053356966945 0 1 7 2 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 130331588232225 0 1 7 2 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 426367256865 0 1 8 7 6 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 589283292705 0 1 7 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 93022383734800 1 5 4 10 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_1 G b1_8))
                                      · exact Or.inr (fast10 11585509676065 0 1 5 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 453241996065 0 1 2 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 134730271965985 0 1 2 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169326809462305 0 1 3 4 5 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 11585258017825 0 1 5 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169352576914465 0 1 5 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 148462678070305 0 1 5 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 132668689761040 1 5 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 150677773898785 0 1 5 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_137 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_4 : G.red 3 4) (r2_9 : G.red 2 9) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 57794523236385 0 1 11 10 7 6 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 130396616589825 0 2 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 3918168225825 0 1 10 7 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167333910086145 0 2 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e49 G with r6_9|b6_9
          · rcases e21 G with r2_5|b2_5
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 57794531631360 2 3 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 57794531623425 0 2 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 95178492936705 0 2 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10310191952385 0 2 3 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 149054239814145 0 2 3 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 619608106785 0 1 6 7 4 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 134730275356705 0 1 5 4 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 134729953203745 0 1 6 7 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 99545336184865 0 1 7 6 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e24 G with r2_8|b2_8
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10310191952385 0 2 3 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 149054239814145 0 2 3 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 5017369535745 0 6 7 10 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 134574213728545 0 1 5 4 8 9 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 123581681139745 0 1 5 4 8 9 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 175945637197345 0 1 5 4 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
            · rcases e48 G with r6_8|b6_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 6152121496065 0 2 3 4 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 179222699341345 0 1 10 4 5 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 185853556053025 0 1 5 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 57794531623425 0 2 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
            · exact Or.inr (fast10 179583152326945 0 1 10 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))

theorem b910_138 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r5_9 : G.red 5 9) (_b1_7 : G.blue 1 7) (r3_4 : G.red 3 4) (r2_9 : G.red 2 9) (_b7_10 : G.blue 7 10) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · exact Or.inl (fast9 74287197653025 0 1 10 11 7 6 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
  · rcases e19 G with r1_11|b1_11
    · exact Or.inl (fast9 53396191475745 0 1 11 7 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150841235669505 0 2 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e24 G with r2_8|b2_8
        · rcases e21 G with r2_5|b2_5
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 132561565397505 0 2 3 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 123799832113665 0 2 3 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
              · rcases e10 G with r1_2|b1_2
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158606822867745 0 1 2 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 74287206040065 0 2 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 111671163224865 0 1 2 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 181421720499745 0 1 5 4 10 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 179810533921825 0 1 10 2 3 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 134794696475425 0 1 2 3 7 6 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
          · rcases e49 G with r6_9|b6_9
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 111671163236865 0 2 3 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 63773092701985 0 1 11 6 7 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 11585258017825 0 1 5 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 132561565397505 0 2 3 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
          · exact Or.inr (fast10 64425918752545 0 1 11 6 7 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))

theorem b910_139 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_4 : G.red 3 4) (r2_9 : G.red 2 9) (b7_10 : G.blue 7 10) (b7_11 : G.blue 7 11) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e14 G with r1_6|b1_6
    · exact Or.inl (fast9 434916333345 0 1 6 7 8 9 2 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_3 G r3_4) (r3_0 G r0_3))
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 654819271425 0 3 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e6 G with r0_8|b0_8
        · exact Or.inl (fast9 315803181825 0 3 2 9 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
        · exact Or.inr (fast10 150677773898785 0 1 5 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
  · rcases e10 G with r1_2|b1_2
    · rcases e57 G with r8_11|b8_11
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 130395291255585 0 1 2 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 74101071320865 0 1 10 11 8 9 2 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_4 (r4_3 G r3_4) (r3_0 G r0_3))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 130395212612385 0 1 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 151075480142625 0 1 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 70802543776545 0 1 2 11 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                · rcases e39 G with r4_9|b4_9
                  · rcases e6 G with r0_8|b0_8
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 130395207451425 0 1 2 3 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e17 G with r1_9|b1_9
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 130395207389985 0 1 2 4 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 414872716065 0 1 2 3 5 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 146237885277985 0 1 5 4 10 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 93086976013840 1 5 4 10 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 98956927923745 0 1 7 6 11 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 130395207451425 0 1 2 3 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 111096043439905 0 1 5 4 10 11 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 169696174538785 0 1 5 4 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e4 G with r0_6|b0_6
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 620463735585 0 1 2 3 4 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 433950565185 0 3 2 1 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e26 G with r2_10|b2_10
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 92771301495585 0 1 2 10 11 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                · rcases e40 G with r4_10|b4_10
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57793088808225 0 1 11 10 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 515553706785 0 1 2 3 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 95176484143905 0 1 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e8 G with r0_10|b0_10
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 483341452065 0 1 2 3 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 130360856101665 0 1 2 3 4 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 10256522871585 0 1 2 8 9 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167486551425825 0 1 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 363082482465 0 1 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 184272723116065 0 1 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 146742735142945 0 1 7 6 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 363082482465 0 1 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 169906057510945 0 1 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e9 G with r0_11|b0_11
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 483341452065 0 1 2 3 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 167538928649985 0 6 7 4 5 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 167400650994465 0 1 2 9 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 185844394854160 1 5 4 7 6 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 414621057825 0 1 2 3 5 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_4 G r4_9) r4_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 185845502985505 0 1 5 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176576041084705 0 1 5 4 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 176293646993185 0 1 5 4 9 8 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 105568276206625 0 1 8 2 3 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e24 G with r2_8|b2_8
                      · rcases e33 G with r3_9|b3_9
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 92977458807585 0 1 2 10 11 5 4 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_0 G r0_9))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 346154287905 0 1 2 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 146744691392545 0 1 5 4 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 93022383734800 1 5 4 10 11 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 92403908446480 1 5 4 10 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_1 G b1_8))
                    · exact Or.inr (fast10 146898202918945 0 1 5 4 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 433950573345 0 1 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e37 G with r4_7|b4_7
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 345902621505 0 3 2 1 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 95284724008720 1 5 7 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 113293807294480 1 5 4 7 6 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_1 G b1_8))
        · rcases e40 G with r4_10|b4_10
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57655647639585 0 1 11 10 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e24 G with r2_8|b2_8
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 95176484143905 0 1 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e39 G with r4_9|b4_9
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 362505868065 0 1 2 8 9 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_0 G r0_3))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 414872716065 0 1 2 3 5 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167538090001185 0 1 2 3 5 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3951375443745 0 1 10 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 652892132385 0 1 6 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 620463735585 0 1 2 3 4 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 95210838435585 0 3 5 4 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 183988933138465 0 1 6 7 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 95140407672865 0 1 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 186334474949665 0 1 5 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 130039697934625 0 1 7 9 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 167561609347105 0 1 5 4 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                      · exact Or.inr (fast10 95140407427105 0 1 5 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 167497184837665 0 1 5 4 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · rcases e39 G with r4_9|b4_9
                · rcases e29 G with r3_5|b3_5
                  · rcases e58 G with r9_10|b9_10
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 132559877260065 0 1 2 3 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                      · exact Or.inr (fast10 75894658991905 0 1 5 11 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 167633546659105 0 1 7 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                  · exact Or.inr (fast10 148462426408225 0 1 5 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 371954321185 0 1 5 4 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e59 G with r9_11|b9_11
            · rcases e32 G with r3_8|b3_8
              · rcases e21 G with r2_5|b2_5
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 298903364385 0 1 2 9 8 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 515501298465 0 1 2 5 4 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                    · exact Or.inr (fast10 111641890127905 0 1 5 4 10 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 167126747268385 0 1 7 3 2 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · exact Or.inr (fast10 111083326308385 0 1 5 4 10 11 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 146744439734305 0 1 5 4 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e38 G with r4_8|b4_8
      · rcases e41 G with r4_11|b4_11
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 74148322056225 0 1 10 11 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
          · rcases e50 G with r6_10|b6_10
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57793164245025 0 1 11 10 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 113458410750465 0 2 9 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e21 G with r2_5|b2_5
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 433849669665 0 1 6 4 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 95178740478465 0 2 3 4 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 132216429880065 0 3 2 9 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                        · exact Or.inr (fast10 167569659020065 0 1 2 3 7 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e32 G with r3_8|b3_8
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 442437503265 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167486662521345 0 2 3 8 9 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 95178740478465 0 2 3 4 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 186334474949665 0 1 5 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 183990107521825 0 1 2 3 9 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 148462678070305 0 1 5 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 167570837930785 0 1 2 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
            · rcases e39 G with r4_9|b4_9
              · rcases e44 G with r5_8|b5_8
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53283369818145 0 1 11 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 654537142785 0 2 3 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150929452511745 0 2 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 506862016545 0 1 6 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 509361795585 0 2 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 494026463265 0 1 8 5 4 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 580699656705 0 2 7 6 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 132577056141825 0 2 3 8 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 369441871905 0 1 4 6 9 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 169352576914465 0 1 5 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 111070129304080 1 2 3 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_1 G b1_4))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 436061014305 0 1 4 5 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 113868181558305 0 1 4 2 3 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 76519145091585 0 2 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 369441868065 0 1 4 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 8287681921825 0 1 2 3 5 4 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 99610861257505 0 1 2 3 11 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 580699656705 0 2 7 6 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                            · rcases e35 G with r3_11|b3_11
                                              · exact Or.inl (fast9 70948722389505 0 2 3 11 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 99610861257505 0 1 2 3 11 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 167634083529505 0 1 2 3 7 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 169326808360225 0 1 4 5 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 76310891855905 0 1 6 11 10 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 169833073230625 0 1 2 3 7 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 130041285456400 1 2 3 9 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_1 G b1_5))
                · rcases e58 G with r9_10|b9_10
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57518208817185 0 1 11 10 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 95051921528865 0 1 8 4 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 113799463126305 0 1 4 3 2 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 76278628845345 0 1 4 11 10 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 95041335079425 0 2 3 4 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 148462428504865 0 1 2 3 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 186253274264080 1 2 3 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 113285225132560 1 2 3 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4))
                      · exact Or.inr (fast10 131981503382305 0 1 2 3 7 6 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113839276306960 1 2 3 7 6 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_1 G b1_5))
              · exact Or.inr (fast10 7178059067920 1 2 3 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
        · rcases e58 G with r9_10|b9_10
          · rcases e3 G with r0_5|b0_5
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57518212019745 0 1 11 10 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e53 G with r7_9|b7_9
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 344731448865 0 1 6 7 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3574856128545 0 1 10 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167608498532865 0 2 3 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 289214534145 0 2 8 9 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                          · exact Or.inr (fast10 75894658139920 1 5 4 11 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 113286645625360 1 2 3 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 148804521767440 1 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
            · exact Or.inr (fast10 148461192823585 0 1 2 3 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 148868946276880 1 2 3 7 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
      · exact Or.inr (fast10 113285226115600 1 2 3 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))

theorem b910_140 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_4 : G.red 3 4) (r2_9 : G.red 2 9) (b7_10 : G.blue 7 10) (b7_11 : G.blue 7 11) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e22 G with r2_6|b2_6
    · rcases e19 G with r1_11|b1_11
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 57793172669985 0 1 11 10 6 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 57793085601825 0 1 11 10 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 57793088808225 0 1 11 10 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e41 G with r4_11|b4_11
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 53397298632225 0 1 11 4 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                · rcases e44 G with r5_8|b5_8
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 53420808763425 0 1 11 4 5 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 92949370150945 0 1 5 10 11 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                  · exact Or.inr (fast10 9158601517345 0 1 5 8 9 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 96759006406945 0 1 5 4 11 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
      · rcases e39 G with r4_9|b4_9
        · rcases e18 G with r1_10|b1_10
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 74285760018465 0 1 10 11 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 74307229612065 0 1 10 11 8 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 74285763221025 0 1 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e49 G with r6_9|b6_9
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 74285888923425 0 1 10 11 4 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_6 r6_9 (r9_0 G r0_9))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 3917086156065 0 1 10 6 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 3919275512865 0 1 10 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 96759006406945 0 1 5 4 11 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 95140239941665 0 1 5 4 11 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_0 G b0_3))
                  · exact Or.inr (fast10 76375661781025 0 1 5 11 10 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
          · rcases e44 G with r5_8|b5_8
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 654537142785 0 2 3 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e49 G with r6_9|b6_9
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 509361795585 0 2 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 652893115425 0 1 6 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 652926661665 0 1 3 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 93011869827585 0 2 6 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 233947007265 0 1 9 4 5 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150839255983905 0 1 9 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 111256837523745 0 1 9 5 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 148657413687585 0 1 9 8 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 225608861985 0 1 9 8 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 111052942780705 0 1 5 4 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150839319029025 0 1 9 6 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 435809356065 0 1 4 5 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 148435517024545 0 1 4 5 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 146237029656865 0 1 5 4 10 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 148804513868065 0 1 5 7 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 150930039701760 2 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
                                · exact Or.inr (fast10 111276277672225 0 1 9 8 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 93011819508225 0 2 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 130396331508225 0 2 6 7 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 131942841624865 0 1 5 4 7 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 61574067235105 0 1 11 6 7 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 96982341298465 0 1 9 8 11 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 111052949435425 0 1 3 2 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e26 G with r2_10|b2_10
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 633625400865 0 1 8 4 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167331930400545 0 1 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 227707160865 0 1 9 6 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 94590618345505 0 1 5 4 11 10 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                              · exact Or.inr (fast10 111276437512225 0 1 9 8 10 11 4 5 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_0 G b0_3))
                          · exact Or.inr (fast10 96759006406945 0 1 5 4 11 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 95140239941665 0 1 5 4 11 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_0 G b0_3))
                · rcases e27 G with r2_11|b2_11
                  · rcases e40 G with r4_10|b4_10
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 653429986305 0 7 6 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 76519145079585 0 1 2 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 95140655932225 0 3 2 1 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 6006917865505 0 1 5 4 10 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                  · exact Or.inr (fast10 148804309395745 0 1 7 6 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · rcases e53 G with r7_9|b7_9
              · rcases e12 G with r1_4|b1_4
                · rcases e21 G with r2_5|b2_5
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 620745864225 0 1 3 2 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 633625531425 0 1 8 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167471093056545 0 1 4 2 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 95178740416545 0 1 4 3 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 130395291190305 0 1 4 2 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 95178740401185 0 1 4 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 620746720545 0 1 4 3 2 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 148460717254945 0 1 7 6 5 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 76484786218785 0 1 4 11 10 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 76280632641825 0 1 4 11 10 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · exact Or.inr (fast10 130105702653985 0 1 5 8 9 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                            · exact Or.inr (fast10 113265137262625 0 1 8 5 4 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 620746720545 0 1 4 3 2 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 113285469874465 0 1 5 6 7 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 94588945606945 0 1 7 6 11 10 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 129766401482785 0 1 4 5 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
              · rcases e27 G with r2_11|b2_11
                · rcases e40 G with r4_10|b4_10
                  · rcases e23 G with r2_7|b2_7
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 95176534459425 0 1 6 2 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 619926991905 0 1 3 2 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e21 G with r2_5|b2_5
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 654814954785 0 1 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 130395207320865 0 1 4 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 371921717025 0 1 4 5 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 167495139002145 0 1 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e33 G with r3_9|b3_9
                                          · rcases e35 G with r3_11|b3_11
                                            · exact Or.inl (fast9 95210835232545 0 1 4 3 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e41 G with r4_11|b4_11
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 111669217036065 0 1 4 6 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                · exact Or.inr (fast10 167488275914785 0 1 5 8 9 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 95140239941665 0 1 5 4 11 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_0 G b0_3))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 620211946785 0 1 4 3 2 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 186116089065505 0 1 3 9 8 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 76383359379745 0 1 6 11 10 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 131960021231905 0 1 5 8 7 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 94589197265185 0 1 6 7 11 10 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 129766401482785 0 1 4 5 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111070122387745 0 1 5 8 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57756847808545 0 1 11 10 4 5 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_0 G b0_3))
                · exact Or.inr (fast10 141099996850465 0 1 5 8 9 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 148805856305185 0 1 5 4 9 8 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_0 G b0_3))
    · rcases e53 G with r7_9|b7_9
      · rcases e44 G with r5_8|b5_8
        · rcases e40 G with r4_10|b4_10
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57754431850785 0 1 11 10 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e17 G with r1_9|b1_9
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 129948535064865 0 1 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 94764163107105 0 1 9 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 241683532065 0 1 9 7 6 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 207322843425 0 1 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 113285469874465 0 1 5 6 7 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 371920774945 0 1 5 4 9 8 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
              · exact Or.inr (fast10 111276026013985 0 1 9 8 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 111052691122465 0 1 5 4 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 111069870729505 0 1 5 8 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 130039664388385 0 1 7 9 8 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 129766400499745 0 1 5 4 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))

theorem b910_141 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_4 : G.red 3 4) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e41 G with r4_11|b4_11
    · rcases e1 G with r0_3|b0_3
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 444685627905 0 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · rcases e29 G with r3_5|b3_5
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 113252000674305 0 2 3 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74285763098145 0 1 10 11 4 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 436097790465 0 2 3 4 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e55 G with r7_11|b7_11
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 132561565397505 0 2 3 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 73668730786305 0 2 10 11 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 92947394998785 0 2 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 129744676073985 0 2 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 88615493579265 0 2 3 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 158845077107745 0 1 3 2 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 150635073057825 0 1 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169841263662625 0 1 5 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 150931184296720 1 3 2 9 8 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_1 G b1_5))
                            · exact Or.inr (fast10 113912283400225 0 1 5 7 6 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 589575889665 0 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 590394765825 0 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 113868181681185 0 1 3 2 4 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 167606810391585 0 1 3 2 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 287919597345 0 1 8 9 5 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 74330400651280 1 5 10 11 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 130041285452560 1 3 2 9 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_1 G b1_5))
                        · exact Or.inr (fast10 74330398554145 0 1 10 11 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 186333938079265 0 1 5 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e8 G with r0_10|b0_10
                  · rcases e35 G with r3_11|b3_11
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 150635077251585 0 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 169687717738000 1 5 4 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 141101103281680 1 5 4 8 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 11431327336225 0 1 5 4 8 9 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 148806274397200 1 5 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
      · exact Or.inr (fast10 95138693032225 0 1 7 6 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 76375795144720 1 5 4 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_1 G b1_7))
  · exact Or.inr (fast10 167569122149665 0 1 7 3 2 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))

theorem b910_142 (_r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (_r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e33 G with r3_9|b3_9
    · rcases e24 G with r2_8|b2_8
      · rcases e17 G with r1_9|b1_9
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 247078470945 0 1 9 3 2 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
          · rcases e9 G with r0_11|b0_11
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 167333910085665 0 1 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 158538098165025 0 1 9 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 167332043703585 0 1 9 3 2 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 167331933603105 0 1 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e27 G with r2_11|b2_11
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 113456007628065 0 1 9 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 451564304385 0 7 6 4 5 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 158535942358305 0 1 9 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 167332031039265 0 1 9 5 4 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 10413688509985 0 1 5 4 3 2 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_0 G b0_7))
                              · exact Or.inr (fast10 167128572646945 0 1 5 4 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 425360643105 0 1 8 2 3 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 113295199782160 1 5 4 3 2 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_1 G b1_8))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 246797371425 0 1 9 5 4 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 167127817672225 0 1 5 4 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 246797371425 0 1 9 5 4 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_0 G r0_8))
              · exact Or.inr (fast10 185853707310625 0 1 5 4 3 2 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 132668689956880 1 5 4 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 148462677214480 1 5 4 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
    · exact Or.inr (fast10 148806274596880 1 5 4 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
  · exact Or.inr (fast10 150677774159905 0 1 5 4 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_143 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e5 G with r0_7|b0_7
    · rcases e24 G with r2_8|b2_8
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 24031736865 0 1 3 2 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e8 G with r0_10|b0_10
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 150635073057825 0 1 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 436342305825 0 1 3 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e21 G with r2_5|b2_5
                · rcases e25 G with r2_9|b2_9
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 151076062102785 0 7 6 4 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e10 G with r1_2|b1_2
                        · rcases e47 G with r5_11|b5_11
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 654819263265 0 1 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 150650364494625 0 1 2 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 150908062532385 0 1 2 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 92361533621025 0 1 2 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 169703627956480 2 3 7 6 9 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_2 G b2_10))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 151140486612225 0 7 6 4 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 654819263265 0 1 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 19736769825 0 1 3 8 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 9896197387905 0 7 6 4 5 2 3 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169623159005200 1 5 4 9 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 148806024036385 0 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 106134105567760 1 2 3 7 6 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
                      · exact Or.inr (fast10 148805856305185 0 1 5 4 9 8 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_0 G b0_3))
                  · exact Or.inr (fast10 95276140929280 2 3 7 6 11 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9))
                · exact Or.inr (fast10 95138704072960 2 3 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 298903352865 0 1 3 9 8 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
            · exact Or.inr (fast10 169687584366625 0 1 5 8 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e40 G with r4_10|b4_10
        · rcases e9 G with r0_11|b0_11
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 167126354912625 0 7 6 4 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 169550144365840 1 5 9 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 176220514842145 0 1 5 9 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 95220306223360 2 3 7 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
    · rcases e27 G with r2_11|b2_11
      · rcases e39 G with r4_9|b4_9
        · rcases e12 G with r1_4|b1_4
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 654815081505 0 1 3 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e40 G with r4_10|b4_10
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 130395207447585 0 1 3 2 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                · rcases e26 G with r2_10|b2_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 148794847410465 0 1 3 8 9 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 652958118945 0 1 3 2 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 92977459901985 0 1 3 10 11 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 148733261013025 0 1 5 9 8 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 148462678070305 0 1 5 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 113548737943585 0 1 5 9 8 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
              · rcases e24 G with r2_8|b2_8
                · rcases e22 G with r2_6|b2_6
                  · rcases e1 G with r0_3|b0_3
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 129743781599265 0 1 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 88581134103585 0 1 3 2 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 95176483157025 0 1 3 2 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 95176593257505 0 1 3 2 11 10 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 620177667105 0 1 3 2 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 123433071777825 0 1 8 9 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 362505845025 0 1 3 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                      · rcases e9 G with r0_11|b0_11
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 95210835244065 0 1 4 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 158690459400225 0 1 3 8 9 4 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_0 G r0_11))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 158699108923425 0 1 4 6 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 7179728868385 0 1 5 2 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 181928526610465 0 1 5 4 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 289742886945 0 1 8 9 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 148724673552640 2 3 8 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                                      · exact Or.inr (fast10 10332088582945 0 1 2 3 8 9 5 4 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_0 G b0_7))
                            · exact Or.inr (fast10 148724673544225 0 1 8 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 130041278144545 0 1 5 9 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                  · exact Or.inr (fast10 111053479647265 0 1 5 4 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 95220306223360 2 3 7 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
          · exact Or.inr (fast10 148806276677665 0 1 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 148806275694625 0 1 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 130041412360225 0 1 5 9 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
  · rcases e23 G with r2_7|b2_7
    · rcases e3 G with r0_5|b0_5
      · rcases e10 G with r1_2|b1_2
        · rcases e39 G with r4_9|b4_9
          · rcases e1 G with r0_3|b0_3
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 654000390945 0 1 2 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e57 G with r8_11|b8_11
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 130395291255585 0 1 2 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 130396616589825 0 2 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158846228497185 0 1 2 7 6 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e12 G with r1_4|b1_4
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 130395212612385 0 1 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 507973731105 0 1 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 186325437263905 0 1 3 7 6 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 183990111895585 0 1 4 5 9 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 185836661400865 0 1 5 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e26 G with r2_10|b2_10
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 92360714748705 0 1 2 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 507973731105 0 1 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 5052861580065 0 1 2 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e8 G with r0_10|b0_10
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 516554134305 0 1 2 7 6 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 289742886945 0 1 8 9 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151115287364385 0 1 2 7 6 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 73669017077025 0 1 10 11 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 92979717341985 0 1 2 10 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                              · rcases e28 G with r3_4|b3_4
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 92361282945825 0 1 2 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                  · rcases e24 G with r2_8|b2_8
                                                    · exact Or.inl (fast9 151067724022785 0 6 7 2 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                    · exact Or.inr (fast10 169687587496720 1 3 2 8 9 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                                                · exact Or.inr (fast10 169760600039440 1 3 4 5 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 131942553391905 0 1 2 7 6 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 113613061783585 0 1 5 8 9 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 169759462662160 1 3 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                                        · exact Or.inr (fast10 106134104584225 0 1 3 7 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 149053703062305 0 1 2 7 6 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 75868030931745 0 1 2 11 10 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_0 G r0_3))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 129743530267425 0 1 2 7 6 10 11 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_0 G r0_3))
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 653993079585 0 1 2 7 6 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                                              · exact Or.inr (fast10 169623159857185 0 1 5 9 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169351725985825 0 1 3 7 6 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169696427180065 0 1 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169352830922785 0 1 3 4 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169343986984225 0 1 5 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 167539242369825 0 1 2 7 6 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 167127179003505 0 5 4 6 7 2 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 169614250113040 1 5 8 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 176220196079905 0 1 5 9 8 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e24 G with r2_8|b2_8
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 167495722075905 0 7 6 4 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 225076323585 0 3 9 8 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 148711788654625 0 1 3 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 131960280785680 1 3 2 8 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                          · exact Or.inr (fast10 185844400402465 0 1 3 7 6 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 371296868385 0 1 6 4 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 93013801968400 1 3 2 10 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))
                    · exact Or.inr (fast10 94783924111120 1 5 9 8 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
            · exact Or.inr (fast10 130041278144545 0 1 5 9 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
          · exact Or.inr (fast10 95138704072720 1 3 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5))
        · exact Or.inr (fast10 113903700816400 1 2 3 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))
      · exact Or.inr (fast10 113903700815905 0 1 3 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
    · exact Or.inr (fast10 113903700812560 1 3 2 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_1 G b1_5))

theorem b910_144 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b8_10 : G.blue 8 10) (r0_9 : G.red 0 9) (b2_4 : G.blue 2 4) (r1_11 : G.red 1 11) (r6_9 : G.red 6 9) (r6_11 : G.red 6 11) (b3_5 : G.blue 3 5) (r6_10 : G.red 6 10) (_b5_8 : G.blue 5 8) (b3_8 : G.blue 3 8) (r7_11 : G.red 7 11) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · exact Or.inl (fast9 58274190166305 0 1 11 6 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
  · rcases e9 G with r0_11|b0_11
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 53429460625185 0 1 11 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 53120229411105 0 1 11 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 53145992923425 0 1 11 6 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 52777974204705 0 1 11 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 70576345942305 0 1 9 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e4 G with r0_6|b0_6
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 52777722546465 0 1 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e27 G with r2_11|b2_11
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 106173607134465 0 5 4 3 2 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 225647621665 0 1 9 8 4 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                        · exact Or.inr (fast10 132668370998800 1 5 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 226182518305 0 1 9 8 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 298940008225 0 1 5 9 8 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 73668722395425 0 1 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 52777722546465 0 1 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 169905737455120 1 5 6 7 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e39 G with r4_9|b4_9
      · exact Or.inl (fast9 53190033115425 0 1 11 7 6 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
      · exact Or.inr (fast10 186332864726305 0 1 5 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
end WildCycles.Offset
