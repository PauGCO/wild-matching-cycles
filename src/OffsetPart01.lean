import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_20 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (r3_11 : G.red 3 11) (b7_11 : G.blue 7 11) (b6_10 : G.blue 6 10) (r4_9 : G.red 4 9) (b9_10 : G.blue 9 10) (b8_11 : G.blue 8 11) (r0_6 : G.red 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e56 G with r8_10|b8_10
  · exact Or.inl (fast9 76373259989505 0 2 3 11 10 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
  · rcases e10 G with r1_2|b1_2
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 94558158865185 0 1 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
      · rcases e22 G with r2_6|b2_6
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 105896868083745 0 1 5 4 9 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 111050828838945 0 1 5 4 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
            · rcases e23 G with r2_7|b2_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 589256131665 0 6 7 2 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_1 G r1_2) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e11 G with r1_3|b1_3
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 508299850785 0 1 3 2 7 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 515552719905 0 1 3 2 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 70371014752545 0 1 3 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 277183018785 0 1 3 9 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 75866461189665 0 1 3 11 10 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · exact Or.inr (fast10 134365460373760 2 3 9 8 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_2 G b2_10))
                                · exact Or.inr (fast10 146524799115520 2 3 8 9 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 70371049289505 0 1 3 11 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 146897350623265 0 1 7 6 10 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 97046525190400 2 3 8 9 11 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e20 G with r2_4|b2_4
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150633180329505 0 1 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 363083465505 0 1 2 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 134576508777505 0 1 3 2 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 149095501345825 0 1 3 2 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e21 G with r2_5|b2_5
                        · rcases e28 G with r3_4|b3_4
                          · rcases e30 G with r3_6|b3_6
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 444680454945 0 1 2 3 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 129742526514465 0 1 5 4 2 10 11 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 146898451182625 0 1 3 2 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 9458934034465 0 1 3 6 7 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 9459251556385 0 1 3 4 5 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 149095500362785 0 1 3 2 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 9940574221345 0 1 3 2 4 5 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
              · rcases e29 G with r3_5|b3_5
                · rcases e7 G with r0_9|b0_9
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 654817903905 0 1 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 287920453665 0 1 8 9 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 619070379105 0 7 6 2 3 1 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 588514805025 0 1 5 3 2 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 149096937567265 0 1 3 2 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 88579546497825 0 1 2 3 11 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e19 G with r1_11|b1_11
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 652958122785 0 1 2 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 620745868065 0 1 2 3 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150633166762785 0 1 2 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169889159464225 0 1 8 3 2 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 57619754551585 0 1 11 10 6 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                              · exact Or.inr (fast10 8811821024545 0 1 8 3 2 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 97047628152865 0 1 8 9 11 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 287920453665 0 1 8 9 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 167827575162145 0 1 8 3 2 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                · rcases e6 G with r0_8|b0_8
                  · rcases e41 G with r4_11|b4_11
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 70957161329265 0 2 3 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 87963483793185 0 1 5 4 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 9022273441825 0 1 9 8 3 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 97266668151040 2 3 5 4 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e14 G with r1_6|b1_6
                      · rcases e41 G with r4_11|b4_11
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 70371049288305 0 2 3 11 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 9458330063905 0 1 7 2 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 97266668151040 2 3 5 4 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                      · exact Or.inr (fast10 9939686286625 0 1 6 7 2 3 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 9940572001825 0 1 4 5 3 2 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
        · rcases e41 G with r4_11|b4_11
          · rcases e7 G with r0_9|b0_9
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 654819263025 0 2 1 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e17 G with r1_9|b1_9
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 88581670847265 0 1 2 3 11 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 88613773001505 0 1 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 88613883101985 0 1 2 3 11 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 70371049288305 0 2 3 11 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150633130980945 0 6 4 5 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 76484785353345 0 2 3 11 10 4 5 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 11026062468385 0 1 7 6 2 3 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 151068935921920 2 3 4 5 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6))
                · rcases e5 G with r0_7|b0_7
                  · rcases e1 G with r0_3|b0_3
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 88613883101985 0 1 2 3 11 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150633130980945 0 6 4 5 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 169550393923105 0 1 9 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 113474512398625 0 1 9 8 7 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 167351907538465 0 1 9 8 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 70371049288305 0 2 3 11 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 151351224984865 0 1 7 6 2 3 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
          · exact Or.inr (fast10 146525399752960 2 3 8 9 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
    · rcases e43 G with r5_7|b5_7
      · rcases e9 G with r0_11|b0_11
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 158699045029665 0 1 5 4 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
          · rcases e30 G with r3_6|b3_6
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 167127183471105 0 2 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 158880846262785 0 2 3 6 7 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_0 G r0_11))
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73667437942305 0 1 10 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 369488070945 0 1 5 4 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 620458693665 0 1 5 2 3 6 7 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_0 G r0_9))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150633685743105 0 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 134576508781345 0 1 2 3 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 8819558662945 0 1 2 3 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 167836416754465 0 1 2 3 8 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132378022396705 0 1 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 97046525190400 2 3 8 9 11 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 123146463512865 0 1 5 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e3 G with r0_5|b0_5
                · rcases e21 G with r2_5|b2_5
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 158331090208545 0 1 4 6 7 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 158605397821185 0 6 7 9 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 167569559007760 1 2 3 6 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_1 G b1_4))
                  · exact Or.inr (fast10 146678563283200 2 3 6 7 10 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                · exact Or.inr (fast10 148435775341345 0 1 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 184054783689505 0 1 2 3 8 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
      · rcases e2 G with r0_4|b0_4
        · rcases e33 G with r3_9|b3_9
          · rcases e9 G with r0_11|b0_11
            · rcases e20 G with r2_4|b2_4
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 158691290941185 0 6 7 8 9 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 515550504225 0 1 5 4 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 360931944225 0 1 5 8 9 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 290313426465 0 1 8 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 483338249505 0 1 5 4 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 150633180329505 0 1 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 92359131424545 0 1 5 10 11 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 151066884928545 0 1 4 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 150907977544305 0 2 3 9 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 151066888138785 0 1 5 4 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 185836664861200 1 2 3 8 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                                        · exact Or.inr (fast10 150656558056225 0 1 2 3 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 131960279806480 1 2 3 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4))
                                  · exact Or.inr (fast10 9459251556880 1 2 3 4 5 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 150633180329505 0 1 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 132603950006800 1 2 6 7 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e29 G with r3_5|b3_5
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 167413530711585 0 1 8 9 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 483338372385 0 1 5 3 2 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 76347342227745 0 1 5 11 10 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 131965711827745 0 1 2 3 8 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 9305739772705 0 1 2 3 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 8820409975585 0 1 2 3 8 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 158626030716705 0 1 5 9 8 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 11431213810465 0 1 2 3 8 9 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11018897343265 0 1 2 3 8 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
              · rcases e6 G with r0_8|b0_8
                · rcases e49 G with r6_9|b6_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 167400651960945 0 2 3 9 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e5 G with r0_7|b0_7
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 92842566377505 0 1 5 10 11 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 111600584650785 0 1 5 4 10 11 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 277434675825 0 2 3 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 6960439570960 1 2 3 8 9 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6))
                        · exact Or.inr (fast10 3597581969185 0 1 10 9 8 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 111340460581120 2 3 8 9 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                  · exact Or.inr (fast10 130032376357120 2 3 8 9 6 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 9459251544865 0 1 2 4 5 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 184054783689505 0 1 2 3 8 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
          · rcases e3 G with r0_5|b0_5
            · rcases e12 G with r1_4|b1_4
              · rcases e8 G with r0_10|b0_10
                · rcases e20 G with r2_4|b2_4
                  · rcases e5 G with r0_7|b0_7
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 150929445975585 0 1 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 150633131111985 0 6 1 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 70371297941025 0 1 5 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 130105741423120 1 2 3 8 9 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_1 G b1_6))
                          · exact Or.inr (fast10 6960439570960 1 2 3 8 9 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 132313597887265 0 1 2 3 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 94783613313280 2 3 9 8 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 134512084271905 0 1 2 3 9 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 6960122049040 1 2 3 8 9 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_1 G b1_4))
            · exact Or.inr (fast10 8132933731105 0 1 2 3 8 9 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
        · exact Or.inr (fast10 8132530684705 0 1 2 3 8 9 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))

theorem b910_21 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (r3_11 : G.red 3 11) (b7_11 : G.blue 7 11) (b6_10 : G.blue 6 10) (r4_9 : G.red 4 9) (b9_10 : G.blue 9 10) (b8_11 : G.blue 8 11) (b0_6 : G.blue 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e10 G with r1_2|b1_2
  · rcases e17 G with r1_9|b1_9
    · rcases e21 G with r2_5|b2_5
      · rcases e56 G with r8_10|b8_10
        · exact Or.inl (fast9 76373118431760 1 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
        · rcases e31 G with r3_7|b3_7
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150634790940705 0 1 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 276861126945 0 1 5 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e12 G with r1_4|b1_4
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 298332686625 0 1 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 52778009839905 0 1 11 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 111052825327905 0 1 5 4 10 11 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
                        · exact Or.inr (fast10 57546555553825 0 1 11 10 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 64279647158305 0 1 11 7 6 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 148806025019425 0 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · rcases e47 G with r5_11|b5_11
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 123433071773985 0 1 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e25 G with r2_9|b2_9
                · rcases e40 G with r4_10|b4_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 113455866074145 0 1 9 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e28 G with r3_4|b3_4
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 88549347509025 0 1 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 111256840472865 0 1 9 4 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 75868570781985 0 1 5 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · exact Or.inr (fast10 5787311183905 0 1 8 9 10 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
                          · exact Or.inr (fast10 5787311767585 0 1 8 9 10 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 5786942666785 0 1 8 9 10 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 87963487126305 0 1 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150907977560865 0 1 2 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74217041647905 0 1 10 11 3 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 207862662945 0 1 9 4 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 70577173170465 0 1 9 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 97046525181985 0 1 8 9 11 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 53356385356065 0 1 11 3 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 5787905062945 0 1 8 9 10 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 57546555553825 0 1 11 10 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74217041647905 0 1 10 11 3 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 3326893914145 0 1 10 4 5 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 148449538753825 0 1 8 3 2 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 148449543995425 0 1 8 3 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148861855221025 0 1 8 3 2 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · rcases e16 G with r1_8|b1_8
              · rcases e20 G with r2_4|b2_4
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 129948536047905 0 1 9 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e2 G with r0_4|b0_4
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 76446123504225 0 2 3 11 10 1 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e38 G with r4_8|b4_8
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150907976381985 0 1 4 9 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 130017253493025 0 1 5 9 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 289214499105 0 1 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 109434060931105 0 1 10 4 5 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 144334967406625 0 1 10 9 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 74112249659425 0 1 10 11 5 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 76311270948865 0 4 5 11 10 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 5942527885345 0 1 4 5 10 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 146678310641920 2 3 7 6 10 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
              · rcases e20 G with r2_4|b2_4
                · rcases e40 G with r4_10|b4_10
                  · rcases e25 G with r2_9|b2_9
                    · rcases e2 G with r0_4|b0_4
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 371384189985 0 1 5 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 132216277001505 0 1 5 9 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 148640233853985 0 1 9 2 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · exact Or.inr (fast10 113540015890465 0 1 8 9 5 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                      · exact Or.inr (fast10 148448407601185 0 1 8 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 148861855221025 0 1 8 3 2 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 146525400727585 0 1 8 9 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 140752964699425 0 1 8 3 2 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · rcases e41 G with r4_11|b4_11
        · rcases e3 G with r0_5|b0_5
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 130038734783025 0 2 1 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · rcases e12 G with r1_4|b1_4
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 88476336145185 0 1 2 3 11 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                · rcases e11 G with r1_3|b1_3
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 298090758705 0 2 1 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 76347348628065 0 2 3 11 10 1 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e31 G with r3_7|b3_7
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 507973742625 0 1 3 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 87963204993825 0 1 2 3 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                              · exact Or.inr (fast10 3597479733025 0 1 10 9 8 3 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 3325724096545 0 1 10 6 7 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 3597477644065 0 1 10 9 8 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 9305488110625 0 1 3 2 5 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 10475597423905 0 1 4 5 2 3 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
          · exact Or.inr (fast10 148870447252225 0 5 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 146524800098560 2 3 8 9 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
    · rcases e23 G with r2_7|b2_7
      · rcases e46 G with r5_10|b5_10
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 131942529000720 1 4 6 7 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 363045718305 0 1 5 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · exact Or.inr (fast10 148870449528865 0 1 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · rcases e29 G with r3_5|b3_5
          · rcases e2 G with r0_4|b0_4
            · rcases e56 G with r8_10|b8_10
              · exact Or.inl (fast9 95137821180705 0 1 2 3 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e41 G with r4_11|b4_11
                · rcases e25 G with r2_9|b2_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 73669292938785 0 1 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150907977560865 0 1 2 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 123146463512865 0 1 5 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e26 G with r2_10|b2_10
                            · rcases e38 G with r4_8|b4_8
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 92397639328545 0 1 2 10 11 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 75868316186145 0 1 3 11 10 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e22 G with r2_6|b2_6
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 92361527354145 0 1 2 10 11 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 581518820385 0 1 5 2 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                            · rcases e27 G with r2_11|b2_11
                                              · rcases e15 G with r1_7|b1_7
                                                · exact Or.inl (fast9 111051488719905 0 1 7 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 517094310945 0 1 5 2 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                  · rcases e40 G with r4_10|b4_10
                                                    · rcases e7 G with r0_9|b0_9
                                                      · exact Or.inl (fast9 95210835493665 0 1 2 3 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e16 G with r1_8|b1_8
                                                        · exact Or.inl (fast9 131954285766945 0 1 8 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                        · rcases e9 G with r0_11|b0_11
                                                          · exact Or.inl (fast9 158330839794465 0 1 2 7 6 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_0 G r0_11))
                                                          · rcases e12 G with r1_4|b1_4
                                                            · rcases e24 G with r2_8|b2_8
                                                              · rcases e37 G with r4_7|b4_7
                                                                · rcases e48 G with r6_8|b6_8
                                                                  · exact Or.inl (fast9 581267162145 0 1 5 2 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                                  · rcases e49 G with r6_9|b6_9
                                                                    · exact Or.inl (fast9 516842652705 0 1 5 2 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                                    · exact Or.inr (fast10 186180230459425 0 1 3 8 9 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 186179861819425 0 1 3 8 9 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 186253144241185 0 1 3 2 8 9 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 184208299589665 0 1 4 5 7 6 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 6960439570465 0 1 3 8 9 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                              · exact Or.inr (fast10 97420176274465 0 1 3 2 11 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 9459251295265 0 1 3 2 5 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 9459251556385 0 1 3 4 5 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 9459219837985 0 1 3 2 6 7 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 150858484744225 0 1 9 8 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                            · exact Or.inr (fast10 7922511795745 0 1 9 8 3 2 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 225930860065 0 1 9 8 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 148668581696545 0 1 9 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 146460975235105 0 1 9 8 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 96982099689505 0 1 9 8 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 148659998052385 0 1 9 8 3 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 150858478147105 0 1 9 8 3 2 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
  · exact Or.inr (fast10 148870445155105 0 1 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_22 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (r3_11 : G.red 3 11) (b7_11 : G.blue 7 11) (b6_10 : G.blue 6 10) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e46 G with r5_10|b5_10
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 92361530042145 0 1 5 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 75866443299105 0 1 3 11 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e41 G with r4_11|b4_11
          · rcases e42 G with r5_6|b5_6
            · rcases e56 G with r8_10|b8_10
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 5721037408545 0 1 9 8 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                · rcases e27 G with r2_11|b2_11
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 113902602945825 0 1 5 6 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 4833854621985 0 1 5 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 129742442694945 0 1 5 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 130038728001825 0 1 5 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 9159712387105 0 1 3 8 9 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 132167569004065 0 1 9 8 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · rcases e20 G with r2_4|b2_4
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 123146180397345 0 1 7 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 92359114712865 0 1 5 10 11 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 92361245198625 0 1 5 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · exact Or.inr (fast10 8350859932705 0 1 3 2 7 6 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                · exact Or.inr (fast10 9241310344225 0 1 3 2 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150633180329505 0 1 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 11358451413025 0 1 3 8 9 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 132305008341025 0 1 3 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
    · rcases e15 G with r1_7|b1_7
      · rcases e27 G with r2_11|b2_11
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 129743244855585 0 1 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e4 G with r0_6|b0_6
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150633180329505 0 1 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e23 G with r2_7|b2_7
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 105554080453665 0 1 7 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 111340735694625 0 1 8 9 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 92374160140065 0 1 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 88250991535905 0 1 8 9 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e30 G with r3_6|b3_6
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 287919474465 0 1 8 9 5 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_0 G r0_6))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 105843177576225 0 1 8 9 3 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 105555669841185 0 1 5 4 2 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 129742526514465 0 1 5 4 2 10 11 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_0 G r0_6))
                                        · exact Or.inr (fast10 134430486503680 2 3 8 9 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_2 G b2_10))
                                      · exact Or.inr (fast10 10332089565985 0 1 2 3 8 9 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_0 G b0_7))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 289500824865 0 1 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 97484003549440 2 3 6 7 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 169623410663425 0 5 4 9 8 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 146524799115520 2 3 8 9 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 134430486495265 0 1 8 9 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                · rcases e16 G with r1_8|b1_8
                  · rcases e3 G with r0_5|b0_5
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 111338588239905 0 1 8 9 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 88248820434465 0 1 8 9 11 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_2 G r2_11) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 132232000119040 2 3 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 11293769819905 0 5 4 9 8 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 134430486495265 0 1 8 9 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
            · rcases e16 G with r1_8|b1_8
              · rcases e1 G with r0_3|b0_3
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 113838177584400 1 5 4 6 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 140738367428385 0 1 7 6 4 5 2 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 652908766065 0 3 2 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 5124741498625 0 6 7 10 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 148724422877185 0 3 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148724422869025 0 1 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 183908761411840 2 3 8 9 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
      · rcases e1 G with r0_3|b0_3
        · rcases e6 G with r0_8|b0_8
          · rcases e27 G with r2_11|b2_11
            · rcases e10 G with r1_2|b1_2
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 590394753585 0 2 1 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e40 G with r4_10|b4_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 75907222340385 0 1 2 11 10 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 76454830670625 0 1 2 11 10 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 130330850034465 0 1 2 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 70370482213665 0 1 2 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 75868577071905 0 1 2 11 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 94596789388065 0 1 2 3 11 10 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_8 (r8_0 G r0_8))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 75866429732385 0 1 3 11 10 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 169888847438080 2 3 8 6 7 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_2 G b2_10))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 94560550601505 0 1 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 9159713370145 0 1 3 8 9 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 148435227808545 0 1 2 7 6 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · exact Or.inr (fast10 151140714959905 0 1 7 2 3 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 113838110299185 0 5 1 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 123733800125985 0 1 5 4 6 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 140739186300705 0 1 5 4 6 7 2 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_3 G r3_11) (r3_0 G r0_3))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e12 G with r1_4|b1_4
                              · rcases e56 G with r8_10|b8_10
                                · exact Or.inl (fast9 131980123767585 0 1 2 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 70957277774625 0 1 2 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150633180329505 0 1 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 11502737708065 0 1 7 2 3 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 92804046031120 1 4 5 10 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_1 G b1_7))
                            · exact Or.inr (fast10 132232000119040 2 3 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 148434157082145 0 1 5 4 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · exact Or.inr (fast10 9093262173985 0 1 7 9 8 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 9159713370640 1 2 3 8 9 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 183908761411840 2 3 8 9 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 148434157082145 0 1 5 4 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
            · rcases e47 G with r5_11|b5_11
              · rcases e7 G with r0_9|b0_9
                · rcases e10 G with r1_2|b1_2
                  · rcases e42 G with r5_6|b5_6
                    · rcases e28 G with r3_4|b3_4
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 654815085345 0 1 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 652959105825 0 1 2 3 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 620746851105 0 1 2 3 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e2 G with r0_4|b0_4
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 113902605042465 0 1 2 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 123146720600865 0 1 2 6 7 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 7259307918625 0 1 7 3 2 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 8818450392865 0 1 7 6 8 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 60036218355745 0 1 11 7 6 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 6159856072225 0 1 7 6 10 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 76528641114145 0 1 7 11 10 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 9159713370640 1 2 3 8 9 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                · rcases e37 G with r4_7|b4_7
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 52778290747425 0 1 11 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 60100635035425 0 1 11 7 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 7323730085665 0 1 7 4 5 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 111712979648545 0 1 7 6 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 6086847864865 0 1 7 6 10 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
  · rcases e46 G with r5_10|b5_10
    · rcases e43 G with r5_7|b5_7
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 75868322476545 0 2 3 11 10 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
        · rcases e18 G with r1_10|b1_10
          · rcases e9 G with r0_11|b0_11
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 158331372341025 0 1 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e47 G with r5_11|b5_11
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 73667402172705 0 1 10 11 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 3300519151905 0 1 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 158846768381985 0 1 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 162143710543905 0 1 10 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 158330553468705 0 1 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 123146463512865 0 1 5 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 129965715654945 0 1 9 8 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 516312159265 0 1 7 2 3 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 158555278300705 0 1 9 8 3 2 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_0 G b0_4))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 129742427949345 0 1 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 370501384225 0 1 6 7 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e17 G with r1_9|b1_9
                            · rcases e21 G with r2_5|b2_5
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 158553019352865 0 1 9 8 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 167349197340705 0 1 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 158554361202465 0 1 9 8 7 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 158330553468705 0 1 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 158535906592545 0 1 9 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 129965715654945 0 1 9 8 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 516312159265 0 1 7 2 3 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 148474419626785 0 1 2 3 6 7 10 11 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_0 G b0_4))
                              · exact Or.inr (fast10 111631630147840 2 3 6 7 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 158331662840865 0 1 3 2 4 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 88185997265185 0 1 9 8 11 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                          · exact Or.inr (fast10 123799832507425 0 1 3 2 6 7 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132232000119040 2 3 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                · exact Or.inr (fast10 53430551475745 0 1 11 7 6 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
            · exact Or.inr (fast10 186043068470785 0 4 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 3952528225825 0 1 10 7 6 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
      · exact Or.inr (fast10 150922909262080 2 3 8 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6))
    · exact Or.inr (fast10 148724422877440 2 3 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))

theorem b910_23 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · exact Or.inl (fast9 289742883105 0 1 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 345580538145 0 1 5 4 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e9 G with r0_11|b0_11
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 158331372337185 0 1 5 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
        · rcases e7 G with r0_9|b0_9
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 620207035425 0 1 5 2 3 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
            · rcases e41 G with r4_11|b4_11
              · rcases e38 G with r4_8|b4_8
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 167127465357345 0 1 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167127113033505 0 1 5 4 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 130362005533185 0 2 3 7 6 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167633650778145 0 1 5 7 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e56 G with r8_10|b8_10
                              · exact Or.inl (fast9 167569226268705 0 1 5 7 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 619640795745 0 2 3 7 6 1 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 276861126945 0 1 5 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 93021248972560 1 6 7 10 11 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_1 G b1_8))
                                  · exact Or.inr (fast10 5524462139425 0 1 6 7 10 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 150634173379185 0 2 3 7 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 186033629071120 1 8 9 6 7 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 11284580964385 0 1 8 9 6 7 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 186261006680320 2 5 4 7 6 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 57691454644480 2 3 11 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 148723538141440 2 3 8 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 113952075826465 0 1 8 3 2 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
      · rcases e26 G with r2_10|b2_10
        · rcases e25 G with r2_9|b2_9
          · rcases e10 G with r1_2|b1_2
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 132310765930785 0 1 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e2 G with r0_4|b0_4
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 581264032545 0 1 2 3 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 551168861985 0 1 5 6 7 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 9897302587425 0 1 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e17 G with r1_9|b1_9
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 131943093242145 0 1 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 92360957068065 0 1 2 10 11 6 7 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_0 G r0_4))
                                      · exact Or.inr (fast10 185832621555745 0 1 8 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 654000402960 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 589853836065 0 1 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 148435513197345 0 1 2 3 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                              · rcases e56 G with r8_10|b8_10
                                                · exact Or.inl (fast9 148803440673825 0 1 5 2 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                · rcases e45 G with r5_9|b5_9
                                                  · exact Or.inl (fast9 276894934305 0 1 5 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 186244937285665 0 1 8 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 276894934305 0 1 5 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 169751157932065 0 1 8 7 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 185832621555745 0 1 8 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 185832621229345 0 1 8 3 2 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 169356554371105 0 1 4 5 6 7 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e29 G with r3_5|b3_5
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 589853836065 0 1 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e24 G with r2_8|b2_8
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 362396873505 0 1 2 8 9 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e55 G with r7_11|b7_11
                                            · exact Or.inl (fast9 92360596353825 0 1 2 10 11 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e38 G with r4_8|b4_8
                                              · rcases e5 G with r0_7|b0_7
                                                · exact Or.inl (fast9 363200938785 0 1 2 8 9 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                                                · rcases e40 G with r4_10|b4_10
                                                  · rcases e51 G with r6_11|b6_11
                                                    · exact Or.inl (fast9 131942838780705 0 1 2 3 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                    · rcases e27 G with r2_11|b2_11
                                                      · rcases e50 G with r6_10|b6_10
                                                        · exact Or.inl (fast9 148435513197345 0 1 2 3 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                        · rcases e4 G with r0_6|b0_6
                                                          · exact Or.inl (fast9 19484996385 0 1 2 8 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                          · rcases e43 G with r5_7|b5_7
                                                            · exact Or.inl (fast9 580898084385 0 1 5 7 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                            · rcases e28 G with r3_4|b3_4
                                                              · rcases e21 G with r2_5|b2_5
                                                                · rcases e7 G with r0_9|b0_9
                                                                  · exact Or.inl (fast9 654278345505 0 1 2 3 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                                  · rcases e56 G with r8_10|b8_10
                                                                    · exact Or.inl (fast9 148803440673825 0 1 5 2 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                                    · rcases e23 G with r2_7|b2_7
                                                                      · rcases e59 G with r9_11|b9_11
                                                                        · exact Or.inl (fast9 132375190766625 0 1 5 2 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                                        · rcases e58 G with r9_10|b9_10
                                                                          · exact Or.inl (fast9 148867865183265 0 1 5 2 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                                          · rcases e46 G with r5_10|b5_10
                                                                            · exact Or.inl (fast9 4400063538465 0 1 5 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                                            · exact Or.inr (fast10 113475879718945 0 1 9 8 3 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                                      · exact Or.inr (fast10 169614248019745 0 1 8 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                                · exact Or.inr (fast10 185832621229345 0 1 8 3 2 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 185832621555745 0 1 8 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 169558128228385 0 1 9 6 7 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 94573729103905 0 1 8 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 169566473224225 0 1 9 7 6 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169356554371105 0 1 4 5 6 7 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169558128232225 0 1 9 6 7 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 186043068339745 0 1 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186043074629665 0 1 9 8 3 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 169549579681825 0 1 9 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11010559067425 0 1 8 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 276861126945 0 1 5 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 76430681178145 0 1 8 11 10 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 186253521732385 0 1 2 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186244931798305 0 1 8 3 2 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 183907899185185 0 1 8 9 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))

theorem b910_24 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r3_10 : G.red 3 10) (b6_11 : G.blue 6 11) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e57 G with r8_11|b8_11
  · exact Or.inl (fast9 113546053585185 0 1 5 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 113524579076385 0 1 5 9 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
    · rcases e21 G with r2_5|b2_5
      · rcases e55 G with r7_11|b7_11
        · exact Or.inl (fast9 74218487619840 2 3 10 11 7 6 4 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_5 G r5_9) (r5_2 G r2_5))
        · rcases e7 G with r0_9|b0_9
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57793087821345 0 1 11 10 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 7902845045025 0 1 9 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e20 G with r2_4|b2_4
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 654818214945 0 1 5 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167400648832545 0 1 5 9 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 149052548474145 0 1 5 4 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 363045718305 0 1 5 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 652943373345 0 1 3 2 4 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_5 G r5_6) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 8057362221345 0 1 5 8 9 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 94848607002880 2 3 8 9 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
                            · exact Or.inr (fast10 184272719721505 0 1 3 2 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 276861130785 0 1 5 9 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 9415979922960 1 5 4 6 7 2 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_1 G r1_9))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 654532937505 0 1 5 4 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 59890433304865 0 1 11 6 7 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 185840957612065 0 1 4 5 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 130292131648545 0 1 5 2 3 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e11 G with r1_3|b1_3
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 483341448225 0 1 3 2 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 515553702945 0 1 3 2 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 4604363822625 0 1 9 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · exact Or.inr (fast10 62082298159360 2 3 11 4 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                                  · exact Or.inr (fast10 52804917164065 0 1 11 4 5 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 184272719721505 0 1 3 2 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 175945638176545 0 1 4 5 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 52812337280545 0 1 11 6 7 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · rcases e53 G with r7_9|b7_9
                  · rcases e6 G with r0_8|b0_8
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 588514808865 0 1 5 2 3 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 289214499105 0 1 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 5018792374785 0 2 3 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 130330785764385 0 1 5 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 97200539050240 2 3 6 7 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                          · exact Or.inr (fast10 148448660242465 0 1 8 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 443262765345 0 1 7 6 4 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                        · exact Or.inr (fast10 52820927080225 0 1 11 6 7 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 111094496991265 0 1 7 6 10 11 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_0 G b0_8))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 113455861631265 0 1 9 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 148723285500160 2 3 8 9 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 53147010168865 0 1 11 7 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e15 G with r1_7|b1_7
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 413196978465 0 1 7 6 4 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e4 G with r0_6|b0_6
                · rcases e22 G with r2_6|b2_6
                  · rcases e12 G with r1_4|b1_4
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 113593299470625 0 1 4 5 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 371384846625 0 1 4 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 588502152225 0 1 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 433950569505 0 1 3 2 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 6599371543665 0 4 5 2 3 10 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_1 G r1_10) r1_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 109578658281505 0 1 10 7 6 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 132668690939905 0 4 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 106281235197985 0 1 3 5 4 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 141465070293025 0 1 4 5 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 62300480357665 0 1 11 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668089319425 0 6 7 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e22 G with r2_6|b2_6
              · rcases e29 G with r3_5|b3_5
                · rcases e20 G with r2_4|b2_4
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 371383863585 0 1 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 113593298487585 0 1 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 369425156385 0 1 6 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 7216392786960 1 6 7 2 3 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_1 G r1_9))
                                · exact Or.inr (fast10 95284663631905 0 1 7 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 106279779914785 0 1 7 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 207860566305 0 1 9 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 123872281526305 0 1 6 7 5 4 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132668050523425 0 1 7 3 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668055765025 0 1 7 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132668150793505 0 1 7 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e6 G with r0_8|b0_8
        · rcases e49 G with r6_9|b6_9
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 8108985583905 0 1 5 4 6 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 146524548440320 2 3 8 9 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 148804320436480 2 3 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
        · rcases e15 G with r1_7|b1_7
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 8109771032865 0 1 7 6 4 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 146524548440320 2 3 8 9 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 150676854752545 0 1 7 3 2 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_25 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (r3_10 : G.red 3 10) (b6_11 : G.blue 6 11) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e5 G with r0_7|b0_7
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 130395209421840 1 5 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
      · rcases e10 G with r1_2|b1_2
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 148436489102625 0 1 5 4 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
          · rcases e14 G with r1_6|b1_6
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 113593298487585 0 1 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 113249753532705 0 1 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e22 G with r2_6|b2_6
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 5500111709985 0 1 5 4 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 371920733985 0 1 5 4 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 95220306223360 2 3 7 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 4400603279985 0 2 3 10 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 148724421894400 2 3 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
            · rcases e2 G with r0_4|b0_4
              · rcases e21 G with r2_5|b2_5
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 130292131648545 0 1 5 2 3 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 589003228785 0 7 6 4 5 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 111053225018145 0 1 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 106215674171425 0 1 6 7 3 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e6 G with r0_8|b0_8
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 9896197392225 0 7 6 4 5 1 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 11584658232865 0 1 6 7 3 2 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 88623487674145 0 1 6 7 11 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 106134071037985 0 1 6 7 3 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
        · rcases e8 G with r0_10|b0_10
          · rcases e7 G with r0_9|b0_9
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 148436489102625 0 1 5 4 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 149052548474145 0 1 5 4 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e2 G with r0_4|b0_4
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 10110358685505 0 8 9 1 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 9896765851425 0 1 5 7 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 88624343302945 0 1 2 3 11 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 123696511075105 0 1 2 3 7 6 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 132668687663905 0 1 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 113593298487585 0 1 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 134730271965985 0 1 2 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
    · rcases e12 G with r1_4|b1_4
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 113546050636065 0 1 4 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
        · rcases e22 G with r2_6|b2_6
          · rcases e2 G with r0_4|b0_4
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 113251107178785 0 1 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 113593298487585 0 1 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e40 G with r4_10|b4_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 371383863585 0 1 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 9019515827745 0 1 9 8 6 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 9003409700385 0 1 9 7 6 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 4400321091105 0 1 4 10 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 6012964061985 0 1 2 3 10 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 111639085400865 0 1 2 3 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 129742432392225 0 1 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 129948540490785 0 1 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 151158203110945 0 1 6 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 95140514382625 0 1 2 3 11 10 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_0 G b0_7))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 148434942780705 0 1 7 6 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 148657408664865 0 1 9 8 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 88614648178465 0 1 7 6 11 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                              · exact Or.inr (fast10 123799590683425 0 1 2 3 7 6 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e16 G with r1_8|b1_8
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 9003409700385 0 1 9 7 6 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 7984354190625 0 1 8 9 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 130451924066560 2 3 7 6 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_2 G b2_9))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 7186067969040 1 7 6 2 3 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_1 G r1_8))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 92938797921825 0 1 3 10 11 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 141245110895905 0 1 7 3 2 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 113903348499745 0 1 7 3 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 141245463212065 0 1 3 7 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e8 G with r0_10|b0_10
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 5980893365025 0 1 2 3 10 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 9897302591265 0 1 5 4 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 123435755145505 0 1 8 9 5 4 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 123435654479905 0 1 8 9 5 4 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 134430737170465 0 1 8 9 5 4 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 140753215374625 0 1 8 3 2 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 158766158332705 0 1 2 3 8 9 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_0 G b0_7))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57754425841185 0 1 11 10 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                      · exact Or.inr (fast10 57692691730465 0 1 11 10 4 5 9 8 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 95220306223360 2 3 7 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
            · rcases e19 G with r1_11|b1_11
              · rcases e15 G with r1_7|b1_7
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 167126360159760 1 7 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 148462678201345 0 4 5 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 95138635989025 0 1 7 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 53357798121505 0 1 11 6 7 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · rcases e19 G with r1_11|b1_11
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 92840023044705 0 2 3 10 11 1 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · exact Or.inr (fast10 111276850182145 0 5 9 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e2 G with r0_4|b0_4
              · rcases e41 G with r4_11|b4_11
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 92977459769985 0 2 3 10 11 4 5 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 62300480357665 0 1 11 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132231747477760 2 3 8 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 53356455945505 0 1 11 6 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 141109695311905 0 1 4 5 9 8 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))

theorem b910_26 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (_b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (_b3_10 : G.blue 3 10) (r5_8 : G.red 5 8) (b3_6 : G.blue 3 6) (b2_7 : G.blue 2 7) (r0_11 : G.red 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · exact Or.inl (fast9 167486665654305 0 1 5 8 9 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e55 G with r7_11|b7_11
    · exact Or.inl (fast9 158692720115745 0 1 5 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
    · rcases e20 G with r2_4|b2_4
      · rcases e56 G with r8_10|b8_10
        · exact Or.inl (fast9 167568153444945 0 2 4 5 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e14 G with r1_6|b1_6
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 507935983905 0 1 6 7 5 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e41 G with r4_11|b4_11
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 167486548215585 0 1 5 8 9 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 362508978465 0 1 5 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 444684501585 0 2 4 5 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 360931944225 0 1 5 8 9 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 167559563510385 0 2 4 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 506962653825 0 2 3 4 5 8 9 1 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_0 G r0_6))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 436346225265 0 2 4 5 8 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 167495192543265 0 1 6 4 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e12 G with r1_4|b1_4
                                          · rcases e22 G with r2_6|b2_6
                                            · rcases e58 G with r9_10|b9_10
                                              · exact Or.inl (fast9 130103153002785 0 1 5 8 9 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 88613823317025 0 1 6 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e51 G with r6_11|b6_11
                                                  · exact Or.inl (fast9 158553152554785 0 1 9 8 5 4 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_6 r6_11 (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 144038863136545 0 1 10 5 4 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                            · rcases e27 G with r2_11|b2_11
                                              · rcases e51 G with r6_11|b6_11
                                                · exact Or.inl (fast9 71021637272865 0 1 6 11 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 73670057293345 0 1 10 11 6 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                                              · exact Or.inr (fast10 186333704577280 2 6 7 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                          · exact Or.inr (fast10 6153081943585 0 1 4 5 10 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 3962115085345 0 1 10 2 3 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 4026539594785 0 1 10 2 3 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 3806761418785 0 1 10 6 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 3807498621985 0 1 10 2 3 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 158699049464385 0 2 3 1 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 167495192543265 0 1 6 4 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e12 G with r1_4|b1_4
                            · rcases e27 G with r2_11|b2_11
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 158836536379425 0 1 6 4 5 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 8068540675105 0 1 3 2 9 8 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 95140404278305 0 1 3 2 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 150634607375905 0 1 4 5 7 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                          · exact Or.inr (fast10 9239826936865 0 1 3 2 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · rcases e49 G with r6_9|b6_9
                · rcases e25 G with r2_9|b2_9
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 167538171578145 0 1 5 4 6 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e59 G with r9_11|b9_11
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74049539999265 0 1 10 11 9 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 130292183730465 0 1 6 4 5 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 362508978465 0 1 5 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 360881559585 0 1 5 8 9 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 74257575288865 0 1 10 11 4 5 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                        · exact Or.inr (fast10 134729958826240 2 3 6 7 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 158909501617185 0 1 3 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 134729958826240 2 3 6 7 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
                        · exact Or.inr (fast10 150677391619105 0 1 3 2 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132668374524160 2 3 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 130041469477120 2 3 6 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_2 G b2_7))
          · rcases e7 G with r0_9|b0_9
            · rcases e41 G with r4_11|b4_11
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 167486548215585 0 1 5 8 9 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 158553018492705 0 1 9 8 5 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 r4_11 (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 362508978465 0 1 5 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 151066889093745 0 2 4 5 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 150993873864225 0 1 5 8 9 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 150993873798945 0 1 5 8 9 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 150993991237665 0 1 5 8 9 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e11 G with r1_3|b1_3
                                              · exact Or.inl (fast9 346154283585 0 2 3 1 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                              · rcases e4 G with r0_6|b0_6
                                                · rcases e37 G with r4_7|b4_7
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 207857621025 0 1 9 5 6 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                                    · rcases e28 G with r3_4|b3_4
                                                      · rcases e22 G with r2_6|b2_6
                                                        · exact Or.inl (fast9 19733505825 0 1 5 8 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                        · rcases e21 G with r2_5|b2_5
                                                          · exact Or.inl (fast9 208713245985 0 1 9 5 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                                          · exact Or.inr (fast10 186334559871760 1 3 2 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                                      · exact Or.inr (fast10 186334560067600 1 3 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                                  · exact Or.inr (fast10 132668691063040 2 3 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                                                · exact Or.inr (fast10 167569659016225 0 1 3 2 7 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 185852670465040 1 6 7 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                                        · exact Or.inr (fast10 186333706343440 1 6 7 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 186093189752080 1 6 7 9 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 167570883757345 0 1 6 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 130405994874145 0 1 6 3 2 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 150920862564945 0 2 8 9 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 167496258725665 0 1 6 7 9 8 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e24 G with r2_8|b2_8
                            · rcases e59 G with r9_11|b9_11
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 111566073891105 0 1 5 4 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · exact Or.inr (fast10 11365616545825 0 1 6 7 9 8 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 169905735361825 0 1 6 7 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169833794651425 0 1 6 3 2 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11585410258465 0 1 4 5 3 2 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 129743506277665 0 1 6 7 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e3 G with r0_5|b0_5
                · rcases e29 G with r3_5|b3_5
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 620743771425 0 1 5 3 2 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167486548215585 0 1 5 8 9 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 207860566305 0 1 9 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 436346499585 0 2 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 129745116742945 0 1 6 3 2 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 363330995745 0 1 5 8 9 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 97484604186880 2 3 5 4 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 92361719187745 0 1 6 10 11 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 148435741787425 0 1 6 3 2 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 132668905768225 0 1 6 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e46 G with r5_10|b5_10
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 167495192543265 0 1 6 4 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 158845663182945 0 7 6 4 5 1 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) r8_11 (r11_0 G r0_11))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 158846231642145 0 1 5 7 6 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 92361721407265 0 1 6 10 11 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_0 G b0_7))
            · rcases e45 G with r5_9|b5_9
              · rcases e3 G with r0_5|b0_5
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 167333627953185 0 1 9 4 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 167333091213345 0 1 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 92867990790400 2 3 6 10 11 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 149161580184865 0 1 6 3 2 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 111051809585185 0 1 6 7 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 111631629164800 2 3 6 7 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
        · rcases e5 G with r0_7|b0_7
          · rcases e49 G with r6_9|b6_9
            · rcases e59 G with r9_11|b9_11
              · rcases e56 G with r8_10|b8_10
                · exact Or.inl (fast9 167568236347425 0 1 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e14 G with r1_6|b1_6
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 506862012705 0 1 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 70598934331425 0 1 9 11 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 96982099697920 2 3 9 8 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 158910087692385 0 7 6 4 5 1 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 75910097639440 1 6 7 11 10 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_1 G b1_8))
                    · exact Or.inr (fast10 9522000577825 0 1 6 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 97046524207360 2 3 8 9 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 132230862741760 2 3 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
          · rcases e16 G with r1_8|b1_8
            · rcases e58 G with r9_10|b9_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 167619793846305 0 1 8 5 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 132230862741760 2 3 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
              · rcases e12 G with r1_4|b1_4
                · rcases e47 G with r5_11|b5_11
                  · rcases e49 G with r6_9|b6_9
                    · rcases e57 G with r8_11|b8_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 132310829828385 0 1 4 6 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 158772937162785 0 1 7 6 4 9 8 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_0 G r0_11))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 158846517706785 0 1 4 5 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 151002534838305 0 1 4 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 11648761165345 0 1 7 5 4 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 113250581174305 0 1 7 6 3 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 97264963559680 2 3 6 7 11 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 132230862741760 2 3 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                  · exact Or.inr (fast10 146524799115520 2 3 8 9 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 9305734730785 0 1 4 2 3 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 8811821024545 0 1 8 3 2 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))

theorem b910_27 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b3_10 : G.blue 3 10) (r5_8 : G.red 5 8) (b3_6 : G.blue 3 6) (b2_7 : G.blue 2 7) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · rcases e49 G with r6_9|b6_9
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 360881555745 0 1 5 8 9 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
      · rcases e29 G with r3_5|b3_5
        · exact Or.inl (fast9 369425156385 0 1 6 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
        · rcases e25 G with r2_9|b2_9
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e58 G with r9_10|b9_10
              · rcases e12 G with r1_4|b1_4
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 113800862959905 0 1 4 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 148867865839905 0 1 4 5 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 113799540771105 0 1 5 4 6 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 6960400760865 0 1 5 8 9 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57754431850785 0 1 11 10 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 9302955002145 0 1 6 4 5 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 111566130511905 0 1 6 4 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 59375048296225 0 1 11 6 7 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 4977924049185 0 1 6 10 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 61871839274785 0 1 11 9 8 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 60100886693665 0 1 11 6 7 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 53367660762145 0 1 11 2 3 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 580699621665 0 1 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 506862012705 0 1 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186179055542305 0 1 7 8 9 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186252069978145 0 1 7 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e56 G with r8_10|b8_10
                  · rcases e21 G with r2_5|b2_5
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 94589197224225 0 1 6 7 11 10 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 7176977647905 0 1 5 4 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 185819482773025 0 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185819734435105 0 1 4 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 185853708293665 0 1 4 5 3 2 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e12 G with r1_4|b1_4
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 580699621665 0 1 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e22 G with r2_6|b2_6
                      · rcases e2 G with r0_4|b0_4
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 132237754566945 0 1 4 9 8 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 95137824966945 0 1 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 581236361505 0 1 4 6 7 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186398095532065 0 1 7 5 4 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186398091400225 0 1 7 2 3 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 130103964762145 0 1 7 8 9 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 186398158120225 0 1 7 6 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e24 G with r2_8|b2_8
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 442468964385 0 1 5 4 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 130103963656225 0 1 7 8 9 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                        · exact Or.inr (fast10 186398158116385 0 1 7 6 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 148868676861985 0 1 7 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 186398896506145 0 1 4 3 2 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e16 G with r1_8|b1_8
            · rcases e56 G with r8_10|b8_10
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 113903944269840 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 148803440347425 0 1 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 57610949034000 1 5 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 370247469345 0 1 7 6 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · exact Or.inr (fast10 76593883152640 2 4 5 11 10 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_2 G b2_9))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 5721037408545 0 1 9 8 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 371383863585 0 1 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · exact Or.inr (fast10 186179056072225 0 1 7 8 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186260719174945 0 1 7 6 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e41 G with r4_11|b4_11
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 132302176127265 0 1 5 8 9 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151046571098145 0 1 5 7 6 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 482483603745 0 1 4 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 579978211905 0 2 3 1 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                              · exact Or.inr (fast10 186334270469665 0 1 3 6 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 151067728216080 1 6 7 5 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                              · exact Or.inr (fast10 74176668915745 0 1 10 11 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 186332865582625 0 1 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e15 G with r1_7|b1_7
                        · rcases e51 G with r6_11|b6_11
                          · rcases e4 G with r0_6|b0_6
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 151067006533665 0 1 4 5 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 88442070665505 0 1 5 4 11 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 88477208543265 0 1 7 6 11 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 186333735704065 0 5 7 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186333704246785 0 6 7 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 132668692046080 2 3 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                        · exact Or.inr (fast10 186333670692385 0 1 7 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186332865582625 0 1 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 132667837661440 2 7 6 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 186107492853025 0 1 8 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e20 G with r2_4|b2_4
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 507935983905 0 1 6 7 5 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
        · rcases e40 G with r4_10|b4_10
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 148794850543905 0 1 5 8 9 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e16 G with r1_8|b1_8
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 130032435789840 1 5 8 9 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                · rcases e56 G with r8_10|b8_10
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 76373112129825 0 1 5 11 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 113902619983905 0 1 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 8349422072385 0 2 3 1 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e8 G with r0_10|b0_10
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 10412698632225 0 1 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 10411004282145 0 1 5 3 2 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 76373108689185 0 1 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 113902537212465 0 2 1 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 176357926519585 0 1 2 3 8 9 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 176284626399265 0 1 3 8 9 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176431221133345 0 1 4 5 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 169687547656225 0 1 3 8 9 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 176365409677345 0 1 3 7 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e19 G with r1_11|b1_11
                          · rcases e2 G with r0_4|b0_4
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 6004367722785 0 1 5 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 94588073751105 0 2 3 1 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 57196086266145 0 1 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 113939196424225 0 1 3 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 106280315794465 0 1 3 2 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 176365403015425 0 4 5 7 6 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e28 G with r3_4|b3_4
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 111067857914145 0 1 5 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 53504023758625 0 1 11 4 5 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 53466059133985 0 1 11 2 3 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 53504026104865 0 1 11 2 3 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 176438703788065 0 1 4 5 7 6 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_0 G b0_11))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e28 G with r3_4|b3_4
                      · rcases e15 G with r1_7|b1_7
                        · rcases e10 G with r1_2|b1_2
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 362508978465 0 1 5 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e18 G with r1_10|b1_10
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 506862012705 0 1 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 369425156385 0 1 6 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 106068522124065 0 1 2 3 4 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 7112475624225 0 1 2 3 4 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 515456128545 0 1 6 4 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                            · rcases e2 G with r0_4|b0_4
                                              · rcases e38 G with r4_8|b4_8
                                                · rcases e11 G with r1_3|b1_3
                                                  · rcases e52 G with r7_8|b7_8
                                                    · exact Or.inl (fast9 36349231905 0 1 2 3 4 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                                    · rcases e57 G with r8_11|b8_11
                                                      · exact Or.inl (fast9 129776741597985 0 1 2 3 4 10 11 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_0 G r0_5))
                                                      · rcases e51 G with r6_11|b6_11
                                                        · exact Or.inl (fast9 76381758554145 0 1 6 11 10 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e4 G with r0_6|b0_6
                                                            · exact Or.inl (fast9 298657972785 0 2 1 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                                            · exact Or.inr (fast10 186333704246785 0 6 7 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 186334307426560 2 3 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                                  · exact Or.inr (fast10 186334304023585 0 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186253525131520 2 3 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                                              · exact Or.inr (fast10 186368952255745 0 4 5 3 2 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186334306120705 0 5 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 179663934621985 0 1 10 7 6 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 130041469477120 2 3 6 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_2 G b2_7))
                          · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186333767160865 0 1 7 2 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186334308409600 2 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 185853171430945 0 1 4 5 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186107459299105 0 1 8 9 6 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 132310765930785 0 1 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e16 G with r1_8|b1_8
                · rcases e11 G with r1_3|b1_3
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 652926661185 0 2 3 1 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 185969407444225 0 9 8 3 2 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186180222072865 0 1 3 8 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185831968490785 0 1 8 3 2 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 113548795060480 2 3 6 9 8 11 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_2 G b2_7))
      · rcases e56 G with r8_10|b8_10
        · rcases e47 G with r5_11|b5_11
          · rcases e2 G with r0_4|b0_4
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 111069871276065 0 1 5 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 130038733799985 0 2 1 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 186253521732385 0 1 2 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186253521863425 0 4 2 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 148723537158400 2 3 8 9 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 369425156385 0 1 6 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 95140659216640 2 4 5 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
  · rcases e24 G with r2_8|b2_8
    · rcases e58 G with r9_10|b9_10
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 95073399474465 0 1 5 4 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 517093984545 0 1 5 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e29 G with r3_5|b3_5
            · rcases e56 G with r8_10|b8_10
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 4625688786465 0 1 9 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 167496259366945 0 1 6 7 9 8 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · exact Or.inr (fast10 186334522131745 0 1 6 3 2 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176292360712225 0 1 6 7 9 8 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 186398409778465 0 1 6 7 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e58 G with r9_10|b9_10
      · rcases e33 G with r3_9|b3_9
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 482734278945 0 1 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 186326469068065 0 1 6 3 2 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186325395342625 0 1 6 7 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186398409778465 0 1 6 7 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_28 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b3_10 : G.blue 3 10) (b5_8 : G.blue 5 8) (r0_6 : G.red 0 6) (r6_9 : G.red 6 9) (b2_8 : G.blue 2 8) (r0_11 : G.red 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e56 G with r8_10|b8_10
  · exact Or.inl (fast9 167568236347425 0 1 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e26 G with r2_10|b2_10
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 131943093242145 0 1 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
      · rcases e14 G with r1_6|b1_6
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 167125823285025 0 1 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 132310765930785 0 1 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 167469368239905 0 1 5 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 167469468878625 0 1 5 4 9 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e41 G with r4_11|b4_11
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 132285865527585 0 1 7 6 9 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 74255696200305 0 2 10 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 132216330193185 0 1 6 9 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · exact Or.inr (fast10 150676922459425 0 1 7 6 2 3 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 516278609185 0 1 7 6 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132167322968320 2 3 9 8 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
        · rcases e2 G with r0_4|b0_4
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 132310765930785 0 1 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 167331993315105 0 1 9 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e3 G with r0_5|b0_5
                · rcases e6 G with r0_8|b0_8
                  · rcases e1 G with r0_3|b0_3
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 167127465330465 0 1 5 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 74255696331345 0 2 10 11 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 185852671448080 1 6 7 2 3 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 726982419745 0 1 6 7 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 111081872269345 0 1 6 7 10 11 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                  · exact Or.inr (fast10 111094758141985 0 1 6 7 10 11 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 5524463126305 0 1 6 7 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 113285191585825 0 1 6 7 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
    · rcases e15 G with r1_7|b1_7
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 167470244954145 0 1 7 6 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 344477567265 0 1 7 6 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e7 G with r0_9|b0_9
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 167264337199185 0 9 6 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e53 G with r7_9|b7_9
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 620494074465 0 2 3 4 5 1 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167471096266785 0 1 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 167401490808945 0 6 7 9 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 158546441535585 0 8 9 4 5 1 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 589289554545 0 2 7 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 482734278945 0 1 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 148660249043200 2 3 9 8 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 167401490808945 0 6 7 9 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 345328879905 0 1 5 4 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e55 G with r7_11|b7_11
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 167608501665825 0 1 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 158838715318305 0 1 5 4 6 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 483338249505 0 1 5 4 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 106173608232225 0 1 5 4 2 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 105760691849505 0 1 9 6 7 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 109513081653025 0 1 10 4 5 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 3335737725985 0 1 10 2 3 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 3343787587105 0 1 10 5 4 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 73711681564705 0 1 10 11 7 6 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 3343218149665 0 1 10 4 5 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 7740665124385 0 1 6 7 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                · rcases e51 G with r6_11|b6_11
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 158546441535585 0 8 9 4 5 1 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 619892453985 0 2 3 6 7 1 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 167402342121585 0 5 4 9 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 5061738718465 0 5 4 10 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 3962230300705 0 1 10 4 5 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 7740665124385 0 1 6 7 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 111714367709440 2 3 5 4 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
            · rcases e14 G with r1_6|b1_6
              · rcases e18 G with r1_10|b1_10
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 167413570404465 0 6 8 9 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e11 G with r1_3|b1_3
                      · rcases e2 G with r0_4|b0_4
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 158845076124225 0 2 3 1 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 444680450625 0 2 3 1 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 482489152065 0 2 3 1 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 167127462195825 0 2 3 4 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 7324934817025 0 5 4 3 2 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 7324935800065 0 4 5 3 2 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 167538927665265 0 6 7 5 4 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 6225427182625 0 1 3 2 10 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 7324936917025 0 1 4 5 3 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e43 G with r5_7|b5_7
                  · rcases e41 G with r4_11|b4_11
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 158837641838625 0 1 5 7 6 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 413478127905 0 1 5 7 6 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 4026402168865 0 1 10 5 4 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 109577509491745 0 1 10 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e30 G with r3_6|b3_6
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 433912580385 0 1 5 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 4026002854945 0 1 10 2 3 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 4026372477985 0 1 10 2 3 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 113975551547425 0 1 4 5 3 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 8423563351585 0 1 6 7 3 2 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e2 G with r0_4|b0_4
        · rcases e51 G with r6_11|b6_11
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 158701058261025 0 1 5 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
            · rcases e40 G with r4_10|b4_10
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 167400652091985 0 2 3 9 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_1 G r1_9) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 111050795288865 0 1 5 4 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 111639205773345 0 1 5 4 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e47 G with r5_11|b5_11
                        · rcases e20 G with r2_4|b2_4
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 158845174547745 0 1 5 4 2 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 148434224301345 0 1 5 3 2 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 75868319123745 0 1 5 11 10 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · exact Or.inr (fast10 167169527932705 0 1 7 4 5 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                          · exact Or.inr (fast10 92402741700385 0 1 7 10 11 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 148477901297185 0 1 7 6 3 2 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 130404669490465 0 1 7 6 2 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e6 G with r0_8|b0_8
                · rcases e22 G with r2_6|b2_6
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 588514805025 0 1 5 3 2 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 92947491520545 0 1 5 10 11 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 588484256625 0 3 2 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 88551323861025 0 1 5 4 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 131959386188065 0 1 7 8 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 9093257865505 0 1 7 9 8 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 7323733411105 0 1 7 3 2 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150847964446785 0 8 9 1 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 11026062468385 0 1 7 6 2 3 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                · rcases e43 G with r5_7|b5_7
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 207892023585 0 1 9 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 7740413466145 0 1 7 6 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 129786131613985 0 1 7 5 4 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
          · rcases e40 G with r4_10|b4_10
            · rcases e7 G with r0_9|b0_9
              · rcases e45 G with r5_9|b5_9
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 111671166369825 0 1 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 167350549020705 0 1 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 167400652091985 0 2 3 9 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_1 G r1_9) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 167402343432225 0 1 5 9 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 169550147887360 2 3 9 8 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                · rcases e37 G with r4_7|b4_7
                  · rcases e28 G with r3_4|b3_4
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 158846516723745 0 1 5 4 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 158537242540065 0 1 9 6 7 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 224781633825 0 1 9 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 225033292065 0 1 9 8 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 111671166369825 0 1 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 620491986465 0 1 5 4 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 167608250007585 0 1 5 4 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e6 G with r0_8|b0_8
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 413478127905 0 1 5 7 6 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e1 G with r0_3|b0_3
                                                · rcases e50 G with r6_10|b6_10
                                                  · exact Or.inl (fast9 95146531356705 0 1 5 4 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · exact Or.inl (fast9 590138917665 0 1 2 3 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e5 G with r0_7|b0_7
                                                      · exact Or.inl (fast9 483591991905 0 2 3 4 5 1 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                      · exact Or.inr (fast10 148870696813345 0 1 2 3 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 148868670990625 0 1 7 5 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 97419320653345 0 1 7 6 11 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 169759462662400 2 3 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                                  · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                            · exact Or.inr (fast10 148454088271120 1 4 5 8 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 130396022916385 0 1 7 3 2 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · exact Or.inr (fast10 169541556855040 2 8 9 5 4 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                  · exact Or.inr (fast10 169614572396800 2 3 8 9 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
              · exact Or.inr (fast10 97483745158945 0 1 7 6 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e7 G with r0_9|b0_9
              · rcases e53 G with r7_9|b7_9
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 620745863745 0 2 3 1 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 148454090613520 1 3 2 8 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 64215474315520 2 3 11 6 7 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_2 G b2_10))
              · exact Or.inr (fast10 7323733411105 0 1 7 3 2 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 92394151896865 0 1 7 10 11 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))

theorem b910_29 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b3_10 : G.blue 3 10) (b5_8 : G.blue 5 8) (r0_6 : G.red 0 6) (r6_9 : G.red 6 9) (b2_8 : G.blue 2 8) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 344477567265 0 1 7 6 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
    · rcases e53 G with r7_9|b7_9
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 482734278945 0 1 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
        · rcases e22 G with r2_6|b2_6
          · rcases e2 G with r0_4|b0_4
            · rcases e56 G with r8_10|b8_10
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 76373263122465 0 1 5 11 10 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 148803440347425 0 1 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 4833854621985 0 1 5 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 95137974976545 0 1 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 148803591340065 0 1 5 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 9238561949985 0 1 5 4 6 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                          · exact Or.inr (fast10 134366312669440 2 3 9 8 5 4 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10))
              · rcases e57 G with r8_11|b8_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 92865937539105 0 1 5 10 11 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 132310765930785 0 1 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 111630649393185 0 1 5 4 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151075561930785 0 1 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 132310916923425 0 1 5 4 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 370500239985 0 2 6 7 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 141181216557345 0 1 4 5 7 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 141181367549985 0 1 4 5 7 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 183908503148065 0 1 8 9 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 185832369574945 0 1 8 2 3 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186259851139105 0 1 4 5 3 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185848662349345 0 1 6 7 3 2 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 483340333665 0 2 3 4 5 1 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 370500239985 0 2 6 7 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 345328879905 0 1 5 4 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 185832619466785 0 1 8 5 4 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e19 G with r1_11|b1_11
              · rcases e48 G with r6_8|b6_8
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 57608531020065 0 1 11 10 8 9 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 345328879905 0 1 5 4 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 185836913190145 0 4 5 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185845503116545 0 4 5 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 57210316678945 0 1 11 10 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
          · rcases e41 G with r4_11|b4_11
            · rcases e16 G with r1_8|b1_8
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 132285865527585 0 1 7 6 9 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e12 G with r1_4|b1_4
                  · rcases e56 G with r8_10|b8_10
                    · exact Or.inl (fast9 76375407132705 0 1 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 289206143265 0 1 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 70740412137585 0 5 4 11 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 132377775120640 2 3 4 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                        · exact Or.inr (fast10 186107494946305 0 5 8 9 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 185819734431265 0 1 4 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185832619136545 0 1 8 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 132167322968320 2 3 9 8 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
      · rcases e12 G with r1_4|b1_4
        · rcases e40 G with r4_10|b4_10
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 148778539944225 0 1 7 6 9 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e3 G with r0_5|b0_5
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 111630649393185 0 1 5 4 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                · rcases e14 G with r1_6|b1_6
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 276615934545 0 2 3 9 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_1 G r1_9) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 6004501907745 0 1 5 4 10 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 482489152065 0 2 3 1 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 371383863585 0 1 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 94558872897825 0 1 7 6 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186326424236065 0 1 3 4 5 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 443515667025 0 2 6 7 1 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 176430969597985 0 1 3 5 4 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 113285225132065 0 1 3 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 482489152065 0 2 3 1 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 186116082775585 0 1 3 9 8 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186187956389665 0 1 6 7 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e14 G with r1_6|b1_6
                · rcases e28 G with r3_4|b3_4
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 579977097825 0 2 3 4 5 1 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · exact Or.inr (fast10 130031487588385 0 1 8 9 7 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_0 G b0_5))
                  · exact Or.inr (fast10 186326421030145 0 5 4 3 2 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186187956389665 0 1 6 7 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e14 G with r1_6|b1_6
            · rcases e11 G with r1_3|b1_3
              · rcases e51 G with r6_11|b6_11
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 132285096790305 0 1 5 4 9 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 483592122945 0 2 3 1 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 186041348154625 0 7 9 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 111714367709440 2 3 5 4 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (fast10 186187913900065 0 1 3 7 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185844366856225 0 1 6 7 3 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186326423130145 0 1 4 5 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e40 G with r4_10|b4_10
    · rcases e37 G with r4_7|b4_7
      · rcases e45 G with r5_9|b5_9
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 148641637861665 0 1 9 6 7 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 276609468705 0 1 5 9 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 94835179978785 0 1 5 9 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 276576045345 0 1 5 9 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 176575575642145 0 1 7 6 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
        · rcases e22 G with r2_6|b2_6
          · rcases e41 G with r4_11|b4_11
            · rcases e56 G with r8_10|b8_10
              · exact Or.inl (fast9 6004501907745 0 1 5 4 10 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 111630649393185 0 1 5 4 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                · rcases e28 G with r3_4|b3_4
                  · rcases e42 G with r5_6|b5_6
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 508285946145 0 1 5 4 7 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 123147604349985 0 1 5 2 3 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 207577577505 0 1 9 6 7 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_5 (r5_0 G r0_5))
                            · exact Or.inr (fast10 93012627580705 0 1 7 10 11 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · exact Or.inr (fast10 186333672785185 0 1 7 3 2 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185844112590625 0 1 7 6 5 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333673111585 0 1 7 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176429480887585 0 1 7 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
          · rcases e2 G with r0_4|b0_4
            · rcases e46 G with r5_10|b5_10
              · rcases e41 G with r4_11|b4_11
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 111630649393185 0 1 5 4 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 95137974976545 0 1 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 132148972879905 0 1 9 6 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                        · exact Or.inr (fast10 8350299350305 0 1 7 6 2 3 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · exact Or.inr (fast10 175961396438305 0 1 7 6 2 3 4 5 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176429480887585 0 1 7 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186325084947745 0 1 7 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 580703118625 0 1 7 6 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 185844045743905 0 1 7 4 5 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 185844048086305 0 1 7 3 2 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_30 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b3_10 : G.blue 3 10) (b5_8 : G.blue 5 8) (r0_6 : G.red 0 6) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e20 G with r2_4|b2_4
    · rcases e56 G with r8_10|b8_10
      · exact Or.inl (fast9 167568153444945 0 2 4 5 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 444684501585 0 2 4 5 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · rcases e18 G with r1_10|b1_10
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 167126646456945 0 2 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e40 G with r4_10|b4_10
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 167125841162865 0 2 3 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 129744674947665 0 2 4 5 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e7 G with r0_9|b0_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130395207447585 0 1 3 2 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 167125805393265 0 6 4 5 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 167126606570865 0 6 7 4 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 130040933720320 2 3 6 9 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 167125805393265 0 6 4 5 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 167127210734145 0 2 3 1 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 93085639927585 0 1 7 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 728118813985 0 1 4 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e6 G with r0_8|b0_8
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 95146414899825 0 2 4 5 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e37 G with r4_7|b4_7
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 94781338781985 0 1 9 8 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 589249664625 0 6 7 4 3 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e7 G with r0_9|b0_9
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 225033292065 0 1 9 8 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 73668974053665 0 1 10 11 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e27 G with r2_11|b2_11
                                                  · exact Or.inl (fast9 73669829682465 0 1 10 11 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e24 G with r2_8|b2_8
                                                    · exact Or.inl (fast9 225888920865 0 1 9 8 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e41 G with r4_11|b4_11
                                                      · exact Or.inl (fast9 95146410783345 0 2 3 4 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                      · exact Or.inr (fast10 150932187193600 2 3 6 9 8 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
                                                · exact Or.inr (fast10 169356558353185 0 1 2 3 6 7 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 167570917311265 0 1 2 3 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 149161613738785 0 1 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 148461258945040 1 2 3 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
                                    · exact Or.inr (fast10 167157537194785 0 1 2 3 6 7 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                              · exact Or.inr (fast10 130041468494080 2 3 6 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_2 G b2_7))
                            · exact Or.inr (fast10 95140660322560 2 3 4 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 57176909873745 0 2 11 10 1 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e47 G with r5_11|b5_11
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 158675003246625 0 1 5 4 9 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 158699162437665 0 1 5 4 9 8 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 129948686026785 0 1 9 5 4 10 11 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_0 G r0_6))
                                      · exact Or.inr (fast10 93022021169185 0 1 3 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 150677392602145 0 1 3 2 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · exact Or.inr (fast10 74321631781120 2 3 10 11 7 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                          · exact Or.inr (fast10 95221438231585 0 1 3 2 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 516849021985 0 1 3 2 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 57757267206400 2 3 11 10 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
          · rcases e23 G with r2_7|b2_7
            · rcases e41 G with r4_11|b4_11
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 167127465330465 0 1 5 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 158331406140705 0 1 5 3 2 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 589289554545 0 2 7 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 371635521825 0 1 5 4 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 111052976293665 0 1 5 4 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 3961978642465 0 1 10 4 5 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 74330717316385 0 1 10 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 3815383908385 0 1 10 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 167127465330465 0 1 5 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 169695038152960 2 3 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
            · rcases e2 G with r0_4|b0_4
              · rcases e40 G with r4_10|b4_10
                · rcases e6 G with r0_8|b0_8
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 588484260465 0 2 3 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 57763021783665 0 2 11 10 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e28 G with r3_4|b3_4
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 94781338781985 0 1 9 8 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 588998006385 0 7 6 4 3 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 444932043345 0 2 3 4 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_1 G r1_4) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 225888920865 0 1 9 8 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 74255696200305 0 2 10 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e22 G with r2_6|b2_6
                                                · exact Or.inl (fast9 588484256625 0 3 2 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                · rcases e50 G with r6_10|b6_10
                                                  · exact Or.inl (fast9 74255729754225 0 6 10 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e37 G with r4_7|b4_7
                                                    · rcases e58 G with r9_10|b9_10
                                                      · exact Or.inl (fast9 167606809277025 0 2 3 4 5 1 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e8 G with r0_10|b0_10
                                                        · rcases e51 G with r6_11|b6_11
                                                          · exact Or.inl (fast9 57763055337585 0 6 11 10 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e55 G with r7_11|b7_11
                                                            · exact Or.inl (fast9 70958000177265 0 6 7 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e38 G with r4_8|b4_8
                                                              · rcases e11 G with r1_3|b1_3
                                                                · exact Or.inl (fast9 371917795905 0 2 3 1 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                                · rcases e47 G with r5_11|b5_11
                                                                  · rcases e53 G with r7_9|b7_9
                                                                    · exact Or.inl (fast9 70959137882145 0 1 5 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                                    · rcases e21 G with r2_5|b2_5
                                                                      · exact Or.inl (fast9 150839259059745 0 1 9 4 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 169760851501840 1 3 2 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                                                                  · exact Or.inr (fast10 169768338338320 1 2 3 7 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_1 G b1_10))
                                                              · rcases e29 G with r3_5|b3_5
                                                                · rcases e43 G with r5_7|b5_7
                                                                  · exact Or.inl (fast9 208464536865 0 1 9 4 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                                                  · exact Or.inr (fast10 11649367355920 1 2 3 6 7 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                                                                · exact Or.inr (fast10 169352829940240 1 2 3 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                                                        · exact Or.inr (fast10 169841629610785 0 1 2 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 169360567448080 1 2 3 6 7 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_1 G b1_10))
                                            · exact Or.inr (fast10 169351977644560 1 2 3 6 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 167569306723105 0 1 2 7 6 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 129778151207440 1 2 3 6 7 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4))
                                  · exact Or.inr (fast10 148474429457185 0 1 2 3 6 7 10 11 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_0 G b0_5))
                                · exact Or.inr (fast10 149161613738785 0 1 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 186253526114560 2 3 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 74258491401505 0 1 10 11 2 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                  · exact Or.inr (fast10 74330717312545 0 1 10 11 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 57757267206400 2 3 11 10 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
              · exact Or.inr (fast10 3815383908385 0 1 10 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 57691453661440 2 3 11 10 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
  · rcases e12 G with r1_4|b1_4
    · rcases e21 G with r2_5|b2_5
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 224789989665 0 1 9 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
        · rcases e15 G with r1_7|b1_7
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 290067907185 0 2 8 9 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e11 G with r1_3|b1_3
              · rcases e41 G with r4_11|b4_11
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 131941551977505 0 1 3 2 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 515552719905 0 1 3 2 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 113250579843105 0 1 7 6 4 11 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 371669074545 0 2 5 4 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 186106922432545 0 1 8 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 436093583985 0 2 5 4 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 185836660548865 0 5 4 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e26 G with r2_10|b2_10
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 129744674948385 0 1 4 5 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 132310766913825 0 1 4 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 5910033871905 0 1 3 2 10 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 130129801519360 2 3 7 6 9 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_2 G b2_8))
                      · exact Or.inr (fast10 74193821835520 2 3 10 11 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8))
                  · exact Or.inr (fast10 169695038152960 2 3 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
              · exact Or.inr (fast10 186253521728545 0 1 3 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e24 G with r2_8|b2_8
            · rcases e28 G with r3_4|b3_4
              · rcases e40 G with r4_10|b4_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 509104833825 0 1 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 111052691081505 0 1 5 4 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 111080893581345 0 1 5 4 10 11 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) r2_6 (r6_0 G r0_6))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 148730573686305 0 1 4 9 8 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 92801509558305 0 1 4 10 11 9 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) r2_6 (r6_0 G r0_6))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 298658760225 0 1 4 9 8 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 75866457011745 0 1 5 11 10 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 436093781025 0 1 5 2 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e10 G with r1_2|b1_2
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast9 360936121185 0 3 2 8 9 1 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                            · exact Or.inr (fast10 151140709998625 0 1 7 4 5 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 176576045400865 0 1 2 3 7 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 111566885896225 0 1 7 3 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 176575508530465 0 1 7 3 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186187704727585 0 1 7 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186179148351265 0 1 7 8 9 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186187712561185 0 1 7 6 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 176292107948065 0 1 7 6 9 8 5 4 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186187704731425 0 1 7 6 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e15 G with r1_7|b1_7
        · rcases e41 G with r4_11|b4_11
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 73669584159345 0 2 10 11 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e3 G with r0_5|b0_5
              · rcases e16 G with r1_8|b1_8
                · rcases e20 G with r2_4|b2_4
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 276615934545 0 2 3 9 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_1 G r1_9) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 289500824145 0 2 8 9 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 444680451105 0 1 3 2 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 436090647105 0 2 3 1 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 169768332263680 2 5 4 7 6 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10))
                            · exact Or.inr (fast10 186260970821665 0 1 6 7 3 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186253521728545 0 1 3 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 57691453661440 2 3 11 10 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 186106922432545 0 1 8 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186253523829505 0 5 2 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 148723538141440 2 3 8 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
        · exact Or.inr (fast10 176292107425825 0 1 7 6 9 8 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 176357921493025 0 1 4 5 8 9 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_0 G b0_11))

theorem b910_31 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b3_10 : G.blue 3 10) (b5_8 : G.blue 5 8) (b0_6 : G.blue 0 6) (_r1_4 : G.red 1 4) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e55 G with r7_11|b7_11
    · exact Or.inl (fast9 123696756033825 0 1 5 4 6 7 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
    · rcases e40 G with r4_10|b4_10
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 76074726066465 0 1 9 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
          · rcases e16 G with r1_8|b1_8
            · rcases e19 G with r1_11|b1_11
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 76072578615585 0 1 9 11 10 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 76072468515105 0 1 9 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 94848313393185 0 1 8 9 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 130331657437200 1 5 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 94845763291425 0 1 8 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 148721916840225 0 1 8 9 6 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e7 G with r0_9|b0_9
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 149052550689345 0 2 3 1 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e56 G with r8_10|b8_10
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 95137823983905 0 1 5 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 87997881398305 0 1 3 2 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 94590656853025 0 1 3 2 11 10 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 95076089869345 0 1 3 2 11 10 9 8 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) b5_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 93085673485825 0 6 7 10 11 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 73669871625505 0 1 10 11 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 151114132772385 0 1 5 4 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 151139903537745 0 2 4 5 1 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 74184128078080 2 3 10 11 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
                            · exact Or.inr (fast10 186253526114560 2 3 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 94845763291425 0 1 8 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 169621737406465 0 7 6 9 8 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 94845763291425 0 1 8 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 57211555827745 0 1 11 10 3 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e46 G with r5_10|b5_10
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 92771297233185 0 1 5 10 11 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 148449542889505 0 1 8 5 4 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 111066147223585 0 1 8 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e11 G with r1_3|b1_3
        · rcases e7 G with r0_9|b0_9
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e16 G with r1_8|b1_8
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 130292215187745 0 1 5 4 6 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 436342305345 0 2 3 1 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 653714063985 0 2 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e2 G with r0_4|b0_4
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 74011011282465 0 1 10 11 9 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 287854463265 0 1 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 588533609025 0 2 3 1 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 113293496177665 0 6 7 2 3 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 167424861610240 2 3 6 9 8 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e45 G with r5_9|b5_9
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 515469818145 0 1 3 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 516275112225 0 1 7 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 111085916680225 0 1 7 6 10 11 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 148733009485825 0 4 5 9 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 148453836612865 0 4 5 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 3326893914145 0 1 10 4 5 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 8820409975585 0 1 2 3 8 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 129757845225505 0 1 8 5 4 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 95284697186305 0 6 7 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 148453838958625 0 1 3 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
  · rcases e40 G with r4_10|b4_10
    · rcases e16 G with r1_8|b1_8
      · rcases e3 G with r0_5|b0_5
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 113610484875825 0 2 1 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 132240331793185 0 1 2 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 132231743956225 0 5 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 132231741859105 0 1 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e51 G with r6_11|b6_11
      · rcases e16 G with r1_8|b1_8
        · rcases e3 G with r0_5|b0_5
          · rcases e10 G with r1_2|b1_2
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 106035320193825 0 1 2 7 6 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · rcases e18 G with r1_10|b1_10
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 106034246468385 0 1 2 3 6 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 95284445528320 2 7 6 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 3326893914145 0 1 10 4 5 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 8820158317345 0 1 2 3 8 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 132231743956225 0 5 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 129757845225505 0 1 8 5 4 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 95284730732800 2 3 7 6 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))

theorem b910_32 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b3_10 : G.blue 3 10) (b5_8 : G.blue 5 8) (b0_6 : G.blue 0 6) (_r1_4 : G.red 1 4) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e22 G with r2_6|b2_6
    · rcases e52 G with r7_8|b7_8
      · exact Or.inl (fast9 371383863585 0 1 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
      · rcases e18 G with r1_10|b1_10
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 94559133041265 0 2 6 7 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
          · rcases e10 G with r1_2|b1_2
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 74101205436705 0 1 10 11 8 9 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
              · rcases e28 G with r3_4|b3_4
                · rcases e3 G with r0_5|b0_5
                  · rcases e56 G with r8_10|b8_10
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 95137888273185 0 1 2 6 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 76373118419745 0 1 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 130038733799985 0 2 1 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 6004374254145 0 2 3 1 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 3659322127905 0 1 10 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 141109446587425 0 1 3 2 9 8 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 289206273825 0 1 8 9 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 289782696225 0 1 8 9 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 290313299745 0 1 8 9 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 73667372938785 0 1 10 11 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 652904457585 0 5 4 6 2 3 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 111338447112225 0 1 8 9 10 11 4 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) r2_5 (r5_0 G r0_5))
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 506900001825 0 1 3 2 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 507940176465 0 2 6 7 1 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 74109670459425 0 1 10 11 4 9 8 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_0 G r0_5))
                                                · exact Or.inr (fast10 167633546659105 0 1 7 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 149160762303745 0 6 7 5 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 111777371602945 0 6 7 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 9522785908225 0 6 7 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 92803950456865 0 1 3 10 11 9 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e25 G with r2_9|b2_9
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 208433206305 0 1 9 2 3 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 223432177185 0 1 9 8 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 207326049825 0 1 9 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 111639088530465 0 1 5 2 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 111053228147745 0 1 5 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 129965720339745 0 1 9 8 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 130307596506145 0 1 8 2 3 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 130307596502305 0 1 8 3 2 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 8811566167585 0 1 8 5 4 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 148449542563105 0 1 8 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 132369180804385 0 1 8 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 113265170808865 0 1 8 5 4 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e23 G with r2_7|b2_7
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 73668974184225 0 1 10 11 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 371635521825 0 1 5 4 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e25 G with r2_9|b2_9
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 3661325993505 0 1 10 8 9 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 73669549623585 0 1 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 589853832225 0 1 3 2 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 148435513193505 0 1 3 2 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 517091177505 0 1 3 2 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                            · rcases e21 G with r2_5|b2_5
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 151003299513360 1 6 7 2 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_1 G r1_10))
                                                · exact Or.inr (fast10 130331917176865 0 1 6 7 3 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 149096939668225 0 5 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 298618075425 0 1 3 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 76384284401665 0 5 4 11 10 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 148724418372865 0 5 8 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 298621208865 0 1 5 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · exact Or.inr (fast10 93013801971745 0 1 3 10 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                          · exact Or.inr (fast10 113613060931585 0 5 4 8 9 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 94848348616705 0 5 8 9 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 141246880502785 0 5 4 2 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · rcases e1 G with r0_3|b0_3
                  · rcases e16 G with r1_8|b1_8
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 652908766065 0 3 2 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 93085673938945 0 6 7 10 11 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 148449542889505 0 1 8 5 4 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 132377775120385 0 3 4 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 132377770738465 0 1 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
        · rcases e24 G with r2_8|b2_8
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 580981949985 0 1 5 7 6 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e27 G with r2_11|b2_11
              · rcases e37 G with r4_7|b4_7
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 148803440347425 0 1 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 225327973665 0 1 9 8 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 516842326305 0 1 5 4 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · exact Or.inr (fast10 74257428140065 0 1 10 11 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                · exact Or.inr (fast10 73695640440865 0 1 10 11 3 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 109369630934305 0 1 10 3 2 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 74039229974305 0 1 10 11 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e28 G with r3_4|b3_4
      · rcases e16 G with r1_8|b1_8
        · rcases e15 G with r1_7|b1_7
          · rcases e40 G with r4_10|b4_10
            · rcases e27 G with r2_11|b2_11
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 131942268360225 0 1 7 6 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 132229158753825 0 1 8 9 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                  · rcases e56 G with r8_10|b8_10
                    · exact Or.inl (fast9 148803440347425 0 1 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 111051547445025 0 1 7 6 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 (r4_0 G r0_4))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 148847259355425 0 1 7 6 4 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 57176342659665 0 2 11 10 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 129743254259745 0 1 7 6 4 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_0 G r0_5))
                              · exact Or.inr (fast10 3597477644065 0 1 10 9 8 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e38 G with r4_8|b4_8
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 150849536132880 1 8 9 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (fast10 94848348616705 0 5 8 9 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 132304758595585 0 5 4 8 9 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 3888113546785 0 1 10 7 6 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 654529802865 0 2 3 4 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e46 G with r5_10|b5_10
                  · rcases e19 G with r1_11|b1_11
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 75879194003745 0 1 8 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 167126362248720 1 7 6 4 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_1 G r1_11))
                        · exact Or.inr (fast10 93085673481985 0 6 7 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57901896992545 0 1 11 10 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 113976394401025 0 6 7 3 2 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 61871594348800 2 3 11 9 8 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
          · exact Or.inr (fast10 92802331478305 0 1 7 10 11 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 94847809653025 0 1 8 9 11 10 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_0 G b0_6))
      · exact Or.inr (fast10 132377775120640 2 3 4 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
  · exact Or.inr (fast10 113613061914625 0 4 5 8 9 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_33 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (b1_9 : G.blue 1 9) (r2_6 : G.red 2 6) (r0_6 : G.red 0 6) (b7_8 : G.blue 7 8) (r2_5 : G.red 2 5) (b8_11 : G.blue 8 11) (r0_4 : G.red 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e55 G with r7_11|b7_11
    · exact Or.inl (fast9 129744673723425 0 1 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
      · rcases e56 G with r8_10|b8_10
        · exact Or.inl (fast9 7176894108705 0 1 5 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 130292131648545 0 1 5 2 3 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 129742526764065 0 1 5 2 3 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
            · rcases e3 G with r0_5|b0_5
              · rcases e5 G with r0_7|b0_7
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 129742510052385 0 1 5 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 436345439265 0 1 5 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 6940821583905 0 1 5 4 9 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 588514805025 0 1 5 3 2 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 97420431335680 2 3 5 4 11 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 92610064582945 0 1 9 10 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 436345439265 0 1 5 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 169550142268705 0 1 9 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e44 G with r5_8|b5_8
                  · rcases e20 G with r2_4|b2_4
                    · rcases e29 G with r3_5|b3_5
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 483338372385 0 1 5 3 2 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 129742510052385 0 1 5 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 516278322465 0 1 7 6 2 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 296510257185 0 1 4 9 8 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 287921693985 0 1 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 75866457007905 0 1 5 11 10 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 362794255905 0 1 5 8 9 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 88406000634145 0 1 4 5 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 362794255905 0 1 5 8 9 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 176576042071585 0 1 4 5 7 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 176576394391585 0 1 4 5 6 7 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 148668833354785 0 1 9 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 150859122429985 0 1 9 8 3 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                    · exact Or.inr (fast10 150859116140065 0 1 9 8 3 2 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e23 G with r2_7|b2_7
                      · rcases e29 G with r3_5|b3_5
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 129742510052385 0 1 5 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 5499860051745 0 1 5 4 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 148660098076705 0 1 9 8 5 4 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_0 G b0_7))
                        · exact Or.inr (fast10 150859122429985 0 1 9 8 3 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                      · exact Or.inr (fast10 123371330636065 0 1 9 8 5 4 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 150859116140065 0 1 9 8 3 2 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
              · exact Or.inr (fast10 148659029757985 0 1 9 8 3 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
  · rcases e56 G with r8_10|b8_10
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 95138945237505 0 2 6 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 95137824310305 0 1 5 2 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
        · rcases e8 G with r0_10|b0_10
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 10412698371105 0 1 5 2 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e42 G with r5_6|b5_6
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 10411071005985 0 1 5 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 148803591340065 0 1 5 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 10411004285985 0 1 5 2 3 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 10411593565185 0 7 6 2 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 76373263122465 0 1 5 11 10 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 140963669757985 0 1 9 8 3 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 105760443434785 0 1 9 7 6 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 10411004285985 0 1 5 2 3 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57608405190945 0 1 11 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · exact Or.inr (fast10 185970060509200 1 9 8 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 148803591340065 0 1 5 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
            · exact Or.inr (fast10 134366307046945 0 1 9 8 3 2 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
    · rcases e37 G with r4_7|b4_7
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 414618965025 0 1 5 2 3 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) r4_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 436093781025 0 1 5 2 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e9 G with r0_11|b0_11
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 167127465526305 0 1 5 2 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e3 G with r0_5|b0_5
                · rcases e51 G with r6_11|b6_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 130086107089185 0 1 5 4 9 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 158331693315105 0 1 3 2 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 158617578047265 0 1 8 9 4 5 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_6 r6_11 (r11_0 G r0_11))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 111052943066145 0 1 5 2 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 362794060065 0 1 5 8 9 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 73667370719265 0 1 10 11 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150634825589505 0 3 2 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 369488074785 0 1 5 4 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 482449201185 0 1 5 6 7 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 169567036920865 0 1 9 2 3 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 11018579817505 0 1 3 2 8 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_0 G b0_10))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 158331657802785 0 1 5 2 3 6 7 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 132164739311905 0 1 9 8 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 7922223849505 0 1 9 8 5 4 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 8818698725665 0 1 6 7 8 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 149160797282320 1 3 7 6 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 276609472545 0 1 5 9 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 167127213672225 0 1 5 4 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 129968260556065 0 1 9 8 2 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                    · exact Or.inr (fast10 95220306223360 2 3 7 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 132173334660385 0 1 9 3 2 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · rcases e48 G with r6_8|b6_8
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 579925005345 0 1 5 2 3 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                · exact Or.inr (fast10 186043068343585 0 1 9 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186051658269985 0 1 9 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e3 G with r0_5|b0_5
        · rcases e29 G with r3_5|b3_5
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 287920453665 0 1 8 9 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 167606842966785 0 6 2 3 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e10 G with r1_2|b1_2
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 483340469025 0 1 2 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 515552723745 0 1 2 3 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 150993877992225 0 1 2 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 73667419137825 0 1 10 11 5 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 150633167676705 0 1 4 6 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 150634795107105 0 1 2 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 111778537292560 1 4 2 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                        · exact Or.inr (fast10 169351721420560 1 4 5 7 6 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 11649363896080 1 4 5 6 7 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                                · exact Or.inr (fast10 92602330277665 0 1 9 10 11 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 414870619425 0 1 5 3 2 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 151334589702400 2 3 8 6 7 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
                              · exact Or.inr (fast10 129968403730465 0 1 9 8 3 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 506962920225 0 1 2 3 5 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 169550013693985 0 1 9 8 5 4 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169549823510305 0 1 9 8 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e46 G with r5_10|b5_10
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 551739278625 0 1 5 3 2 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 167125842093345 0 1 4 6 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e51 G with r6_11|b6_11
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 506960823585 0 1 5 3 2 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150993991237665 0 1 5 8 9 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169695231837985 0 1 4 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 130105700135440 1 2 3 8 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_1 G b1_4))
                            · exact Or.inr (fast10 92868333679120 1 2 3 10 11 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_1 G b1_4))
                      · exact Or.inr (fast10 149160999596560 1 2 3 7 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 76593771262480 1 2 3 11 10 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
              · rcases e44 G with r5_8|b5_8
                · rcases e20 G with r2_4|b2_4
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 483338372385 0 1 5 3 2 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 506962920225 0 1 2 3 5 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 360931817505 0 1 5 8 9 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 186334472127265 0 1 2 3 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186042951357985 0 1 9 8 3 2 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186042688110625 0 1 9 8 5 4 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e9 G with r0_11|b0_11
            · rcases e5 G with r0_7|b0_7
              · rcases e10 G with r1_2|b1_2
                · rcases e14 G with r1_6|b1_6
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 414870623265 0 1 5 2 3 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 167606859727905 0 1 6 2 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 444936291105 0 1 2 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 150635077239585 0 1 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 436345439265 0 1 5 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 150633198199665 0 3 2 5 4 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 185969943204880 1 9 8 2 3 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 11220157960225 0 1 9 8 6 7 4 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 94783227338785 0 1 9 8 11 10 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                  · exact Or.inr (fast10 149160763613200 1 6 7 4 5 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 149161534370320 1 2 3 5 4 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 111276706066465 0 1 9 8 10 11 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 186042957647905 0 1 9 8 3 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 113475194540065 0 1 9 8 3 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))

theorem b910_34 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (b1_9 : G.blue 1 9) (r2_6 : G.red 2 6) (r0_6 : G.red 0 6) (b7_8 : G.blue 7 8) (_r2_5 : G.red 2 5) (b8_11 : G.blue 8 11) (b0_4 : G.blue 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e47 G with r5_11|b5_11
    · rcases e43 G with r5_7|b5_7
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 287920453665 0 1 8 9 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
        · rcases e20 G with r2_4|b2_4
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 76373112129825 0 1 5 11 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 588514805025 0 1 5 3 2 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73667435849505 0 1 10 11 5 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                · rcases e42 G with r5_6|b5_6
                  · rcases e49 G with r6_9|b6_9
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 75866457007905 0 1 5 11 10 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 506960823585 0 1 5 3 2 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e46 G with r5_10|b5_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 52778861286945 0 1 11 5 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 362794060065 0 1 5 8 9 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · exact Or.inr (fast10 57210316678945 0 1 11 10 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 9021320488225 0 1 9 8 2 3 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 132167150232865 0 1 9 8 2 3 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_0 G b0_4))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 360931817505 0 1 5 8 9 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 148723527749665 0 1 8 9 6 7 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 129984309624865 0 1 9 6 7 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 94572908265505 0 1 8 3 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 129967053244705 0 1 9 8 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
      · exact Or.inr (fast10 113475193557025 0 1 9 8 3 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 148659028774945 0 1 9 8 3 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 129967062679585 0 1 9 8 7 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))

theorem b910_35 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (b1_9 : G.blue 1 9) (r2_6 : G.red 2 6) (r0_6 : G.red 0 6) (b7_8 : G.blue 7 8) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e40 G with r4_10|b4_10
    · rcases e56 G with r8_10|b8_10
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 6004367722785 0 1 5 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
        · rcases e12 G with r1_4|b1_4
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 167569558536225 0 1 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 130041023496225 0 1 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 6893573732385 0 1 4 9 8 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 167568219635745 0 1 5 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57608531020065 0 1 11 10 8 9 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (fast10 185970060182800 1 9 8 3 2 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 111258856210465 0 1 9 3 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 113977697915920 1 4 5 2 3 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_1 G b1_9))
      · rcases e14 G with r1_6|b1_6
        · rcases e2 G with r0_4|b0_4
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 167538135094305 0 1 6 2 3 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e5 G with r0_7|b0_7
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 371920733985 0 1 5 4 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 167125871707425 0 1 5 3 2 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 123514807126305 0 1 5 4 9 8 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 148795001536545 0 1 5 8 9 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 167538168640545 0 1 3 2 6 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 130030269434145 0 1 8 9 4 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 111050795292705 0 1 5 4 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 167539245514785 0 1 5 7 6 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 94783225768225 0 1 9 8 11 10 7 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 75880923703585 0 1 8 11 10 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 111050795292705 0 1 5 4 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 129984299575585 0 1 9 6 7 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e12 G with r1_4|b1_4
                          · rcases e8 G with r0_10|b0_10
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 151075512713265 0 6 1 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 167125807743825 0 6 2 3 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 167607396597825 0 7 6 1 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 167125841290065 0 3 2 6 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_1 G r1_6) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 92601474656545 0 1 9 10 11 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 106281235194640 1 3 2 5 4 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 141465070412560 1 3 2 5 4 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 169558732195105 0 1 9 3 2 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 106281233962000 1 4 5 2 3 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 123370093971745 0 1 9 8 7 6 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                · rcases e47 G with r5_11|b5_11
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 75868319123745 0 1 5 11 10 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 5723589797665 0 1 9 8 10 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 150859123021345 0 1 9 8 3 2 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
          · exact Or.inr (fast10 5722517174305 0 1 9 8 10 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
        · rcases e47 G with r5_11|b5_11
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 75868319123745 0 1 5 11 10 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 75866423334945 0 1 5 11 10 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 5722515941665 0 1 9 8 10 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 132668089976080 1 6 7 3 2 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
    · rcases e19 G with r1_11|b1_11
      · rcases e8 G with r0_10|b0_10
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 150633166742385 0 3 2 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
          · exact Or.inr (fast10 6821759133985 0 1 9 8 7 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 11219805759265 0 1 9 8 7 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 185968870577680 1 9 8 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
  · rcases e40 G with r4_10|b4_10
    · rcases e43 G with r5_7|b5_7
      · rcases e41 G with r4_11|b4_11
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 94558154422305 0 1 5 4 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
          · rcases e44 G with r5_8|b5_8
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 298372499745 0 1 4 9 8 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · exact Or.inr (fast10 185849681765665 0 1 4 5 2 3 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186042956150305 0 1 9 8 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 176146549925665 0 1 9 8 7 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 186042958239265 0 1 9 8 3 2 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 186040811279905 0 1 9 8 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_36 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (r4_9 : G.red 4 9) (b3_7 : G.blue 3 7) (b1_9 : G.blue 1 9) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e5 G with r0_7|b0_7
    · rcases e56 G with r8_10|b8_10
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 167568219635745 0 1 5 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57610946936865 0 1 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e28 G with r3_4|b3_4
            · rcases e40 G with r4_10|b4_10
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 167155835622945 0 1 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 4831841847585 0 1 5 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 185969525412880 1 9 8 2 3 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 185967897494800 1 9 8 3 2 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 185970060509200 1 9 8 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e21 G with r2_5|b2_5
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 436345439265 0 1 5 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e40 G with r4_10|b4_10
            · rcases e47 G with r5_11|b5_11
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 414870623265 0 1 5 2 3 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 167125871711265 0 1 5 2 3 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 289751238945 0 1 8 9 4 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 167127214924545 0 3 2 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 167351085475105 0 1 9 8 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 94560554787585 0 3 2 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 167351085475105 0 1 9 8 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
              · rcases e14 G with r1_6|b1_6
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 414870623265 0 1 5 2 3 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 158331942884385 0 1 5 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 167125822432545 0 1 6 5 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e12 G with r1_4|b1_4
                            · rcases e3 G with r0_5|b0_5
                              · rcases e1 G with r0_3|b0_3
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 167125872616305 0 3 2 5 4 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 169476850996240 1 9 8 2 3 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 167351085475105 0 1 9 8 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                              · exact Or.inr (fast10 167333916067105 0 1 9 3 2 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                            · exact Or.inr (fast10 132667315217680 1 4 5 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 140945636607265 0 1 9 3 2 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 93021247340800 2 6 7 10 11 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_2 G b2_8))
                · rcases e28 G with r3_4|b3_4
                  · rcases e2 G with r0_4|b0_4
                    · rcases e7 G with r0_9|b0_9
                      · rcases e38 G with r4_8|b4_8
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 652939318305 0 1 5 2 3 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 414870623265 0 1 5 2 3 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 6599623529505 0 1 5 2 3 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 652956029985 0 1 5 2 3 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 620495062305 0 1 4 3 2 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 167125888422945 0 1 5 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e20 G with r2_4|b2_4
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 158331694171425 0 1 4 3 2 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 654282531585 0 3 2 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 167351085475105 0 1 9 8 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 132667284993040 1 6 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                      · exact Or.inr (fast10 76592289310480 1 4 5 11 10 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 95284692547600 1 6 7 5 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 167568209892385 0 1 6 2 3 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 6599623529505 0 1 5 2 3 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 111776565314320 1 6 2 3 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 111777605497360 1 2 3 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 111777647982625 0 1 6 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 148435740808225 0 1 6 2 3 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132667284996880 1 6 2 3 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
            · rcases e3 G with r0_5|b0_5
              · rcases e44 G with r5_8|b5_8
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 436346495745 0 3 2 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 167351085475105 0 1 9 8 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                · rcases e59 G with r9_11|b9_11
                  · rcases e14 G with r1_6|b1_6
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151114722181185 0 7 6 1 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 169550108722465 0 1 9 8 2 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 95283891880720 1 6 2 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 61871594348800 2 3 11 9 8 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 9021321471265 0 1 9 8 2 3 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · rcases e2 G with r0_4|b0_4
          · rcases e14 G with r1_6|b1_6
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 158845663313985 0 7 6 1 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
              · rcases e40 G with r4_10|b4_10
                · rcases e1 G with r0_3|b0_3
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 290319565425 0 2 8 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 277434675825 0 2 3 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 94559124556065 0 1 6 7 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e42 G with r5_6|b5_6
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 589535077665 0 1 6 7 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 167125838030625 0 1 5 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 508219133985 0 1 5 6 7 8 9 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_0 G r0_3))
                                        · rcases e8 G with r0_10|b0_10
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 150633163613985 0 1 5 6 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 413729786145 0 1 5 6 7 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e25 G with r2_9|b2_9
                                                · exact Or.inl (fast9 588481128225 0 1 5 6 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                                · rcases e46 G with r5_10|b5_10
                                                  · exact Or.inl (fast9 111050729425185 0 1 6 5 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e12 G with r1_4|b1_4
                                                    · rcases e3 G with r0_5|b0_5
                                                      · rcases e37 G with r4_7|b4_7
                                                        · rcases e59 G with r9_11|b9_11
                                                          · exact Or.inl (fast9 130330853179425 0 1 5 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e58 G with r9_10|b9_10
                                                            · exact Or.inl (fast9 113838178762785 0 1 5 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e34 G with r3_10|b3_10
                                                              · exact Or.inl (fast9 113249768278305 0 1 5 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                              · rcases e38 G with r4_8|b4_8
                                                                · rcases e20 G with r2_4|b2_4
                                                                  · rcases e45 G with r5_9|b5_9
                                                                    · exact Or.inl (fast9 369422211105 0 1 6 5 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                                                    · rcases e11 G with r1_3|b1_3
                                                                      · exact Or.inl (fast9 588501168705 0 2 3 1 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                                      · rcases e7 G with r0_9|b0_9
                                                                        · rcases e16 G with r1_8|b1_8
                                                                          · exact Or.inl (fast9 652941210225 0 2 3 4 5 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                                                                          · exact Or.inr (fast10 113912540308240 1 3 2 6 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_1 G b1_8))
                                                                        · exact Or.inr (fast10 130470374290465 0 1 3 2 5 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                                  · exact Or.inr (fast10 92941384311040 2 4 5 10 11 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                                                                · exact Or.inr (fast10 130307601998080 2 3 8 4 5 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                                                        · exact Or.inr (fast10 94783929852160 2 3 9 8 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                                                      · exact Or.inr (fast10 150841241650465 0 1 9 3 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 149161533133840 1 4 5 2 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                                          · exact Or.inr (fast10 169567288575265 0 1 9 3 2 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 148668581692705 0 1 9 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 76375694475520 2 5 4 11 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 94560550400625 0 2 3 4 11 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_1 G r1_10) r1_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 76375694475520 2 5 4 11 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6))
                                  · exact Or.inr (fast10 169477385766160 1 9 8 3 2 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 149161533133840 1 4 5 2 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 167376855254305 0 1 9 3 2 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                        · exact Or.inr (fast10 132313348522240 2 5 4 3 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                  · exact Or.inr (fast10 94783351597345 0 1 9 8 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 277434675825 0 2 3 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 92868368892160 2 5 4 10 11 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6))
            · rcases e44 G with r5_8|b5_8
              · rcases e40 G with r4_10|b4_10
                · rcases e47 G with r5_11|b5_11
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 76347342227745 0 1 5 11 10 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 111704104239105 0 7 6 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 53212904620065 0 1 11 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 62300480357665 0 1 11 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132668089976080 1 6 7 3 2 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 9522788123920 1 6 7 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 93085673482000 1 6 7 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 225076467745 0 1 9 8 3 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
    · rcases e56 G with r8_10|b8_10
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 167568219635745 0 1 5 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e26 G with r2_10|b2_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 132310765930785 0 1 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e28 G with r3_4|b3_4
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 4831841847585 0 1 5 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 113475879718945 0 1 9 8 3 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 88187112742945 0 1 9 8 11 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 113475871332385 0 1 9 8 3 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 111276848085025 0 1 9 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 186043068339745 0 1 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_37 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (r6_8 : G.red 6 8) (b3_9 : G.blue 3 9) (r2_11 : G.red 2 11) (r0_5 : G.red 0 5) (b9_10 : G.blue 9 10) (b9_11 : G.blue 9 11) (r1_2 : G.red 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e56 G with r8_10|b8_10
  · exact Or.inl (fast9 75892199523105 0 1 2 11 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
  · rcases e43 G with r5_7|b5_7
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 75868577071905 0 1 2 11 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
      · rcases e23 G with r2_7|b2_7
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 654031848225 0 1 2 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e15 G with r1_7|b1_7
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 370299896865 0 1 7 2 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e12 G with r1_4|b1_4
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 148435516983585 0 1 4 5 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 131942814254625 0 1 4 6 7 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 87986827441185 0 1 3 2 11 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 225577404705 0 1 9 8 6 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 40137864225 0 1 3 2 7 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73667406488865 0 1 10 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 87962668250145 0 1 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 109514485430305 0 1 10 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 167376855258145 0 1 9 2 3 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e4 G with r0_6|b0_6
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 111050833281825 0 1 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150634258367265 0 1 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 225107772705 0 1 9 8 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 370568332065 0 1 2 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 158361186404385 0 1 4 5 7 6 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                                      · rcases e42 G with r5_6|b5_6
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 140759843342625 0 1 7 6 8 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 186186841142305 0 1 3 2 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 11341271544865 0 1 3 2 9 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 140759843342625 0 1 7 6 8 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 167834444772385 0 1 3 2 8 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                          · exact Or.inr (fast10 9142281843745 0 1 3 2 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 27233847585 0 1 4 5 7 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 130443618361600 2 3 8 7 6 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9))
                          · exact Or.inr (fast10 130430985121825 0 1 3 6 7 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                · rcases e30 G with r3_6|b3_6
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150633180325665 0 1 5 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e44 G with r5_8|b5_8
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 223461411105 0 1 9 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 73667406488865 0 1 10 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 517100028705 0 1 2 3 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 39569544225 0 1 7 2 3 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 131942277207585 0 1 7 6 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 111712103790625 0 1 4 5 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 525684938785 0 1 4 5 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 11577357198625 0 1 4 5 2 3 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169896025745185 0 1 4 5 8 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 99544461436705 0 1 4 5 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 148434948786465 0 1 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · exact Or.inr (fast10 6186485385505 0 1 4 5 10 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_0 G b0_9))
            · rcases e30 G with r3_6|b3_6
              · rcases e2 G with r0_4|b0_4
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 225579132705 0 1 9 8 6 3 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150633180325665 0 1 5 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e42 G with r5_6|b5_6
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 75866429743905 0 1 2 11 10 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 509046965025 0 1 2 3 6 8 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_0 G r0_5))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73667406488865 0 1 10 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 75868322464545 0 1 2 11 10 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 75868291990305 0 1 2 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 298342417185 0 1 2 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e6 G with r0_8|b0_8
                                            · exact Or.inl (fast9 40134538785 0 1 5 4 7 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 111712971814945 0 1 7 6 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 130469032394785 0 1 7 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 11292284315425 0 1 7 9 8 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 169600480544545 0 1 7 9 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169806705098785 0 1 7 6 5 4 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 11575809893665 0 1 7 6 2 3 8 9 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_0 G b0_10))
                · rcases e22 G with r2_6|b2_6
                  · rcases e50 G with r6_10|b6_10
                    · rcases e29 G with r3_5|b3_5
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 225579132705 0 1 9 8 6 3 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 129744612901665 0 1 2 3 6 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e20 G with r2_4|b2_4
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 57174698518305 0 1 11 10 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167125890515745 0 1 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 76446233002785 0 1 2 11 10 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 92939612741665 0 1 7 10 11 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 176438134607905 0 1 7 6 5 4 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 92802164361505 0 1 7 10 11 9 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 5124707944225 0 1 7 10 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 92802173796385 0 1 7 10 11 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111704382533665 0 1 7 6 10 11 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                  · exact Or.inr (fast10 10476298331425 0 1 7 6 2 3 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_0 G b0_4))
              · rcases e46 G with r5_10|b5_10
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 75868322464545 0 1 2 11 10 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · exact Or.inr (fast10 151140772237345 0 1 7 6 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (fast10 113937773842465 0 1 7 6 3 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
        · rcases e42 G with r5_6|b5_6
          · rcases e2 G with r0_4|b0_4
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 75868291007265 0 1 2 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · rcases e47 G with r5_11|b5_11
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 140960918276385 0 1 9 8 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 40137868065 0 1 2 3 7 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e9 G with r0_11|b0_11
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 158626136654625 0 1 2 9 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 158331090204705 0 1 4 6 7 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 652958122785 0 1 2 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 5125590714145 0 1 4 10 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 132218857153825 0 1 4 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 186042816681505 0 1 9 8 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e5 G with r0_7|b0_7
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 298878173985 0 1 2 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 70409418769185 0 1 2 11 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 97202243641600 2 3 5 4 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                            · exact Or.inr (fast10 132150394642465 0 1 9 4 5 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 132150142984225 0 1 9 4 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 76117390170145 0 1 9 11 10 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 132232000119040 2 3 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
            · rcases e14 G with r1_6|b1_6
              · rcases e15 G with r1_7|b1_7
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 148434980243745 0 1 7 5 4 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 140960918276385 0 1 9 8 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                      · exact Or.inr (fast10 132232000119040 2 3 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 10120956892705 0 1 9 8 3 2 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (fast10 151140705129505 0 1 7 2 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
              · exact Or.inr (fast10 10476549989665 0 1 6 7 2 3 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_0 G b0_4))
          · exact Or.inr (fast10 94848607002880 2 3 8 9 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
    · rcases e1 G with r0_3|b0_3
      · rcases e22 G with r2_6|b2_6
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 369494598465 0 3 2 1 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e23 G with r2_7|b2_7
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150634790913825 0 1 5 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e15 G with r1_7|b1_7
                · rcases e30 G with r3_6|b3_6
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 111050812069665 0 1 5 4 10 11 2 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_3 G r3_6) (r3_0 G r0_3))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 442521391905 0 1 2 4 5 9 8 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_0 G r0_3))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 75866429743905 0 1 2 11 10 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 652955903265 0 1 5 4 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 129742511837985 0 1 2 4 5 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_0 G r0_3))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 73667406488865 0 1 10 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 442519295265 0 1 5 4 2 9 8 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_0 G r0_3))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 370568332065 0 1 2 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 113249835324705 0 1 5 4 2 11 10 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_0 G r0_3))
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 23457994785 0 1 5 4 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 167827580657920 2 3 8 4 5 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                                        · exact Or.inr (fast10 11477282363425 0 1 6 7 5 4 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 6805820757025 0 1 9 2 3 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 442519295265 0 1 5 4 2 9 8 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_0 G r0_3))
                                · exact Or.inr (fast10 93061045100800 2 3 8 10 11 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_2 G b2_9))
                      · exact Or.inr (fast10 11220879365665 0 1 9 8 3 2 4 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_7 b7_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169532682698785 0 1 9 4 5 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169767982170145 0 1 7 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e8 G with r0_10|b0_10
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 150633216090945 0 3 2 1 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e2 G with r0_4|b0_4
                  · rcases e6 G with r0_8|b0_8
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 75905097990945 0 1 2 11 10 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 148724674535680 2 3 8 9 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 150883929179425 0 1 9 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 105778729603105 0 1 9 8 3 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 169532565260065 0 1 9 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 92786771042560 2 3 8 10 11 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
      · rcases e50 G with r6_10|b6_10
        · rcases e15 G with r1_7|b1_7
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 57176309105265 0 2 11 10 6 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (fast10 130332129206305 0 1 4 5 7 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
          · exact Or.inr (fast10 167568958922785 0 1 7 5 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
        · rcases e12 G with r1_4|b1_4
          · rcases e17 G with r1_9|b1_9
            · rcases e18 G with r1_10|b1_10
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 150783490590480 1 9 8 6 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 57177161531985 0 2 11 10 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 9241314534145 0 3 2 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 3888361480225 0 1 10 6 7 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
            · exact Or.inr (fast10 167333659451425 0 1 9 4 5 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
          · exact Or.inr (fast10 8350863695905 0 1 4 5 7 6 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))

theorem b910_38 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (r6_8 : G.red 6 8) (b3_9 : G.blue 3 9) (r2_11 : G.red 2 11) (_r0_5 : G.red 0 5) (b9_10 : G.blue 9 10) (b9_11 : G.blue 9 11) (b1_2 : G.blue 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e5 G with r0_7|b0_7
    · rcases e4 G with r0_6|b0_6
      · rcases e31 G with r3_7|b3_7
        · exact Or.inl (fast9 92361278387745 0 1 5 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e6 G with r0_8|b0_8
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 92874526950945 0 1 5 10 11 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 92361530045985 0 1 5 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e12 G with r1_4|b1_4
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 148435485526305 0 1 4 6 7 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e8 G with r0_10|b0_10
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 111085189531425 0 1 4 5 10 11 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 57177160417905 0 2 11 10 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 76281211728400 1 2 3 11 10 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6))
                      · exact Or.inr (fast10 11615293948705 0 1 2 3 6 7 5 4 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 b9_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 186368636957200 1 2 3 6 7 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 57619541656065 0 2 11 10 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 130293547282960 1 2 3 6 7 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4))
          · rcases e37 G with r4_7|b4_7
            · rcases e51 G with r6_11|b6_11
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 123147855877665 0 1 5 4 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 148435200444705 0 1 6 7 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · exact Or.inr (fast10 111713223995425 0 1 6 7 10 11 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 132604263154465 0 1 2 3 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 95221304541985 0 1 2 3 11 10 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 132377770738465 0 1 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e43 G with r5_7|b5_7
      · rcases e50 G with r6_10|b6_10
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 148435516983585 0 1 4 5 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 148730526304545 0 1 5 9 8 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · exact Or.inr (fast10 151005148966945 0 1 4 5 9 8 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
        · exact Or.inr (fast10 132378022396705 0 1 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 95041730659105 0 1 2 3 11 10 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
  · rcases e4 G with r0_6|b0_6
    · rcases e37 G with r4_7|b4_7
      · rcases e9 G with r0_11|b0_11
        · rcases e56 G with r8_10|b8_10
          · exact Or.inl (fast9 148459926849825 0 1 5 4 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 158331120678945 0 1 5 4 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
            · rcases e7 G with r0_9|b0_9
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 158361185421345 0 1 5 4 7 6 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                · rcases e55 G with r7_11|b7_11
                  · rcases e2 G with r0_4|b0_4
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 105555133285665 0 1 5 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 150785368653825 0 9 8 6 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 57837480321280 2 3 11 10 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8))
                        · exact Or.inr (fast10 169685575697185 0 1 2 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 8351111594785 0 1 2 3 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                  · exact Or.inr (fast10 95220556898560 2 3 6 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (fast10 8385479656225 0 1 2 3 6 7 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 186251265655585 0 1 2 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e5 G with r0_7|b0_7
        · rcases e14 G with r1_6|b1_6
          · rcases e8 G with r0_10|b0_10
            · rcases e15 G with r1_7|b1_7
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 150633148868385 0 1 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e7 G with r0_9|b0_9
                  · rcases e22 G with r2_6|b2_6
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 652955899425 0 1 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 111053227951905 0 1 5 4 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 150784859703105 0 9 8 1 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 149097109860880 1 2 3 5 4 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 94848354361600 2 3 8 9 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                  · exact Or.inr (fast10 167814846890785 0 1 2 3 5 4 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
              · exact Or.inr (fast10 113613168259600 1 2 3 8 9 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_1 G b1_7))
            · rcases e57 G with r8_11|b8_11
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 141179957283105 0 1 5 4 6 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · exact Or.inr (fast10 11340703351585 0 1 2 3 9 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 99462862619425 0 1 2 3 11 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 9159461712400 1 2 3 8 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 10332089565985 0 1 2 3 8 9 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_0 G b0_7))
    · exact Or.inr (fast10 132377770738465 0 1 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_39 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (r6_8 : G.red 6 8) (b3_9 : G.blue 3 9) (r2_11 : G.red 2 11) (b0_5 : G.blue 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e4 G with r0_6|b0_6
    · rcases e58 G with r9_10|b9_10
      · exact Or.inl (fast9 148868733864225 0 1 7 6 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 57176909742705 0 2 11 10 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e23 G with r2_7|b2_7
          · rcases e16 G with r1_8|b1_8
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 94558964155425 0 1 7 2 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 141244381792545 0 1 5 4 6 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 148459926849825 0 1 5 4 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e20 G with r2_4|b2_4
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 516358997025 0 1 7 2 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 654566491425 0 1 5 4 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 517161092385 0 1 5 4 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150634790913825 0 1 5 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 113249852097825 0 1 5 4 2 11 10 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_0 G r0_6))
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 444935177505 0 1 5 4 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 15439590945 0 1 8 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 113252251206945 0 1 5 4 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e52 G with r7_8|b7_8
                                                · exact Or.inl (fast9 36896531745 0 1 5 4 2 3 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 57893567668480 2 3 11 10 6 7 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9))
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 95146530243600 1 5 4 2 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 92941634985985 0 5 4 10 11 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 132240585744385 0 5 4 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 57177161531985 0 2 11 10 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 130041562497025 0 5 4 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 3879524196385 0 1 10 7 6 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 132286127890465 0 1 6 7 9 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 5125341153025 0 5 4 10 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e17 G with r1_9|b1_9
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 57177161531985 0 2 11 10 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 151142585816065 0 5 4 2 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111274023811105 0 1 9 8 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 109212439509025 0 1 10 8 9 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 132375198122785 0 1 2 3 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · rcases e25 G with r2_9|b2_9
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 516892657185 0 1 5 4 7 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                · exact Or.inr (fast10 113539619049505 0 1 8 9 3 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 132229169243425 0 1 8 9 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · rcases e14 G with r1_6|b1_6
            · rcases e18 G with r1_10|b1_10
              · rcases e17 G with r1_9|b1_9
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 515552588385 0 2 3 4 5 1 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 158330553464865 0 1 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 57177161531985 0 2 11 10 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 141179957283105 0 1 5 4 6 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (fast10 92941634985985 0 5 4 10 11 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 92868469557505 0 5 4 10 11 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 186115967641345 0 5 4 9 8 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 9021321467425 0 1 9 8 3 2 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 3879440311585 0 1 10 7 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 580955759905 0 1 6 7 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 132240334086145 0 5 4 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 92939613724705 0 1 7 10 11 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))

theorem b910_40 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (b7_10 : G.blue 7 10) (b3_11 : G.blue 3 11) (b4_9 : G.blue 4 9) (r6_8 : G.red 6 8) (b3_9 : G.blue 3 9) (b2_11 : G.blue 2 11) (r5_6 : G.red 5 6) (r1_7 : G.red 1 7) (r0_4 : G.red 0 4) (b2_9 : G.blue 2 9) (b3_10 : G.blue 3 10) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e31 G with r3_7|b3_7
    · exact Or.inl (fast9 14837713185 0 1 8 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e58 G with r9_10|b9_10
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167632660856865 0 1 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 148867932291105 0 1 5 6 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 8131254485025 0 1 7 6 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 111338563633185 0 1 8 9 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 183908509753600 2 3 8 9 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11))
      · rcases e6 G with r0_8|b0_8
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 14300973345 0 1 8 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 130330853179425 0 1 5 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 92801496317985 0 1 5 10 11 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 123734623322145 0 1 7 5 4 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 183908509753600 2 3 8 9 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_2 G b2_11))
            · rcases e22 G with r2_6|b2_6
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 23463539265 0 2 3 1 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 40638952065 0 2 3 5 4 6 7 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_0 G r0_8))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e50 G with r6_10|b6_10
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 148473634947105 0 1 7 5 4 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 95146531356705 0 1 5 4 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 95147604836385 0 1 5 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 95147337449505 0 1 7 5 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 369443287665 0 2 3 6 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 507750189345 0 1 7 5 4 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 181862934257920 2 3 6 7 10 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11))
                                    · exact Or.inr (fast10 132218863559440 1 3 2 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 362765943345 0 2 1 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 169840192406305 0 1 2 3 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169840192402465 0 1 3 2 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169806951634465 0 1 6 7 3 2 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 167152464494625 0 1 7 5 4 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 186253525131520 2 3 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                            · exact Or.inr (fast10 186232051413025 0 1 3 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 517093984545 0 1 5 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 167138742961185 0 1 8 2 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 167155919488545 0 1 5 4 6 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 653745522465 0 1 7 5 4 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 167151625504545 0 1 4 5 6 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 158344262648865 0 1 8 2 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 95247460283425 0 1 3 2 11 10 6 7 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) b4_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 97482879480865 0 1 3 2 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 113939442779425 0 1 4 3 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 9141429548065 0 1 3 2 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 186231799754785 0 1 3 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186034232254720 2 8 9 4 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 132356300419105 0 1 3 5 4 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · rcases e47 G with r5_11|b5_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 75906973565025 0 4 5 11 10 1 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e7 G with r0_9|b0_9
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 131980929073185 0 1 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 654567289425 0 2 3 5 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_1 G r1_5) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 186333705683200 2 6 7 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 74395108279585 0 1 10 11 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 3849459430945 0 1 10 7 6 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 132231748460800 2 3 8 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
        · rcases e46 G with r5_10|b5_10
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 92801496317985 0 1 5 10 11 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e14 G with r1_6|b1_6
              · rcases e19 G with r1_11|b1_11
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 57174727756065 0 1 11 10 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 23463539265 0 2 3 1 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 130405206341665 0 1 3 6 7 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e30 G with r3_6|b3_6
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 369443287665 0 2 3 6 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 60037066150945 0 1 11 2 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 62236055852065 0 1 11 2 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 132603944392225 0 1 6 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
          · rcases e14 G with r1_6|b1_6
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 23463539265 0 2 3 1 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 95219432829985 0 1 3 2 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 132603944392225 0 1 6 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
  · rcases e9 G with r0_11|b0_11
    · rcases e50 G with r6_10|b6_10
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 94845889216545 0 1 8 9 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
        · rcases e6 G with r0_8|b0_8
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 167632660856865 0 1 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e22 G with r2_6|b2_6
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 167413653307425 0 1 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 167125890511425 0 2 3 1 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 167276214353985 0 9 8 1 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 95247082796065 0 1 3 2 11 10 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 88375839634465 0 1 3 2 11 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 186260690141440 2 6 7 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 167125890511425 0 2 3 1 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 76529345769505 0 1 3 11 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
    · rcases e14 G with r1_6|b1_6
      · rcases e11 G with r1_3|b1_3
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 369493619265 0 2 3 1 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
          · rcases e28 G with r3_4|b3_4
            · rcases e22 G with r2_6|b2_6
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 506899018785 0 1 3 2 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e50 G with r6_10|b6_10
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 652955899425 0 1 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 129742464955425 0 1 3 2 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 297259337505 0 1 7 9 8 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 111050800837665 0 1 3 2 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 94558070737185 0 1 5 6 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 183841790121505 0 1 9 8 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 32618337825 0 1 5 4 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 132375187633185 0 1 3 2 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                    · rcases e56 G with r8_10|b8_10
                                      · exact Or.inl (fast9 6618704458785 0 1 3 2 8 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                                      · exact Or.inr (fast10 148668833354785 0 1 9 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 113458550428705 0 1 9 2 3 11 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_0 G b0_7))
                              · exact Or.inr (fast10 183844078642465 0 1 9 8 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 129951122609185 0 1 9 2 3 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 186107247796480 2 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
              · exact Or.inr (fast10 176129752471585 0 1 9 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186025778762785 0 1 9 2 3 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186163217708065 0 1 3 2 9 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 176404026529825 0 1 6 7 5 4 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
end WildCycles.Offset
