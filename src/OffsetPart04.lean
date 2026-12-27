import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_83 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (b5_11 : G.blue 5 11) (b4_7 : G.blue 4 7) (b2_8 : G.blue 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · rcases e34 G with r3_10|b3_10
    · rcases e14 G with r1_6|b1_6
      · rcases e57 G with r8_11|b8_11
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 92865791865345 0 2 3 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 130395257459745 0 1 6 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e48 G with r6_8|b6_8
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 111080798502945 0 1 6 3 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 111630545928225 0 1 6 3 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e35 G with r3_11|b3_11
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 151076867162145 0 1 6 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 132310812890145 0 1 6 2 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 150634759483425 0 1 6 4 5 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 150633149002785 0 1 6 2 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 94575230813985 0 1 6 8 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_0 G r0_4))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 113546100771105 0 1 6 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 94575239196705 0 1 6 8 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 702384919585 0 1 8 2 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 57864104641825 0 1 11 10 2 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 76448709740065 0 1 5 11 10 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 167825854845985 0 1 8 2 3 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                      · exact Or.inr (fast10 113949786330145 0 1 8 2 3 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 113546100771105 0 1 6 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169889163968545 0 1 8 5 4 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 167827264110625 0 1 8 6 7 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
        · rcases e35 G with r3_11|b3_11
          · rcases e8 G with r0_10|b0_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 150633148872225 0 1 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 150634759483425 0 1 6 4 5 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e56 G with r8_10|b8_10
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 6004423606305 0 1 6 3 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 6627193869345 0 1 6 2 3 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 7176941294625 0 1 6 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 113902583043105 0 1 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 130038775187745 0 1 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 76568687214625 0 1 8 11 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e49 G with r6_9|b6_9
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 443548250625 0 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 150908058105345 0 4 5 9 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 150920939861505 0 4 8 9 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 113838158533665 0 1 6 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 92947487930145 0 1 3 10 11 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 111639205658625 0 4 5 3 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 92947488387105 0 1 3 10 11 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 95146527962145 0 1 3 2 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e42 G with r5_6|b5_6
                                                · rcases e5 G with r0_7|b0_7
                                                  · rcases e41 G with r4_11|b4_11
                                                    · exact Or.inl (fast9 150633183654945 0 1 3 2 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e15 G with r1_7|b1_7
                                                      · exact Or.inl (fast9 111051606147105 0 1 7 3 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                      · exact Or.inr (fast10 132667786090000 1 7 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                                  · exact Or.inr (fast10 113540153804065 0 1 8 9 2 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
                                                · exact Or.inr (fast10 186398698512640 2 3 5 6 7 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                          · exact Or.inr (fast10 149161365479680 2 3 5 4 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 150849250686465 0 8 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 149160999592720 1 3 2 7 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 150847908509265 0 8 9 6 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 132668691055120 1 2 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 76446224167425 0 2 3 11 10 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 151068008804385 0 1 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 132302222944545 0 1 6 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                          · rcases e29 G with r3_5|b3_5
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 151002580926465 0 4 5 3 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 131985791256865 0 1 5 4 7 6 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_0 G b0_8))
                                            · exact Or.inr (fast10 167374881056545 0 1 9 4 5 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                      · rcases e10 G with r1_2|b1_2
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 75868316197665 0 1 2 11 10 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 151019643496225 0 1 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 167512322229025 0 1 2 3 9 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 76117715648545 0 1 9 11 10 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 149096940961825 0 1 5 4 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 113838158533665 0 1 6 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e9 G with r0_11|b0_11
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 590345429025 0 1 6 4 5 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 111050733745185 0 1 6 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 57174745635105 0 1 11 10 3 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 186261006649360 1 5 4 7 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 167651199688960 2 3 5 4 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
                        · exact Or.inr (fast10 151158525263905 0 1 5 4 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 94848354353185 0 1 8 9 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e48 G with r6_8|b6_8
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 130103199697185 0 1 6 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e51 G with r6_11|b6_11
                  · rcases e23 G with r2_7|b2_7
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 507972760065 0 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 73669292938785 0 1 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 75866361653025 0 1 6 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 70370682557985 0 1 6 11 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 296409860385 0 1 6 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e56 G with r8_10|b8_10
                                      · exact Or.inl (fast9 130038775187745 0 1 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 129743312213025 0 1 7 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 169905422075425 0 1 7 4 5 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169841633001505 0 1 5 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 111341028769825 0 1 8 9 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 169904614692385 0 1 5 4 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169905956849185 0 1 5 4 7 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 134794699866145 0 1 5 4 7 6 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169906057510945 0 1 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e4 G with r0_6|b0_6
            · rcases e51 G with r6_11|b6_11
              · rcases e49 G with r6_9|b6_9
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 443548250625 0 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 75866361653025 0 1 6 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 75868240699425 0 1 6 11 10 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 8066821032225 0 1 7 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 129743312213025 0 1 7 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 132668320867600 1 5 4 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 111777065170960 1 7 4 5 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 113265275917345 0 1 8 2 3 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 57838048518400 2 3 11 10 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (fast10 106280125691920 1 5 4 7 6 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 105568592745505 0 1 8 2 3 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e27 G with r2_11|b2_11
        · rcases e6 G with r0_8|b0_8
          · rcases e11 G with r1_3|b1_3
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 113838175302945 0 1 3 6 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 92360990602785 0 1 3 10 11 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 92359104149025 0 1 3 10 11 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 167633708123425 0 1 6 7 2 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
            · exact Or.inr (fast10 105916485083920 1 3 2 8 9 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6))
          · exact Or.inr (fast10 149096625405985 0 1 6 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 130469065918480 1 6 7 4 5 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_1 G b1_9))
    · rcases e4 G with r0_6|b0_6
      · rcases e55 G with r7_11|b7_11
        · rcases e50 G with r6_10|b6_10
          · rcases e14 G with r1_6|b1_6
            · rcases e49 G with r6_9|b6_9
              · rcases e5 G with r0_7|b0_7
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 130040922673185 0 1 6 9 8 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 443548250625 0 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 148436590863105 0 3 2 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 105851398424865 0 1 6 9 8 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 130105347182625 0 1 6 8 9 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 481951302945 0 1 7 3 2 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 92360646684705 0 1 6 10 11 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 131943056888865 0 1 6 2 3 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 95212026212865 0 2 3 7 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 167825853862945 0 1 8 2 3 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 113293807290640 1 5 4 7 6 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_1 G b1_8))
                            · exact Or.inr (fast10 74038922256640 2 3 10 11 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5))
                        · exact Or.inr (fast10 149096036001040 1 7 4 5 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 129757950333985 0 1 8 2 3 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 74330722935040 2 3 10 11 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 7323763636240 1 6 7 4 5 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 7324079192080 1 5 4 7 6 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
        · exact Or.inr (fast10 95284925528080 1 5 4 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 6612546245665 0 1 8 2 3 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 149096625414400 2 3 6 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))

theorem b910_84 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (b0_3 : G.blue 0 3) (r7_8 : G.red 7 8) (r2_4 : G.red 2 4) (r9_10 : G.red 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 57545850915105 0 1 11 10 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
  · rcases e18 G with r1_10|b1_10
    · exact Or.inl (fast9 3596498860065 0 1 10 9 8 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 148868935791105 0 2 3 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
      · rcases e26 G with r2_10|b2_10
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 130103963623680 2 3 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
          · rcases e48 G with r6_8|b6_8
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167633731203585 0 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 3596876317185 0 2 10 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e38 G with r4_8|b4_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 76308818768385 0 2 3 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 5787619587585 0 4 8 9 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 516302652705 0 1 7 3 2 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 95074470408705 0 2 3 7 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 6971614306560 2 3 7 6 9 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                  · exact Or.inr (fast10 146460975235105 0 1 9 8 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 88251285137185 0 1 8 9 11 3 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 105843471634465 0 1 8 9 3 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 57545985688065 0 2 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · exact Or.inr (fast10 141026953046305 0 1 8 9 6 7 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 57545985688065 0 2 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · exact Or.inr (fast10 148657414711585 0 1 9 8 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · rcases e43 G with r5_7|b5_7
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167633920131585 0 2 4 5 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e39 G with r4_9|b4_9
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 113800611705345 0 2 3 7 6 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 57520508248320 2 3 11 10 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 581482140705 0 1 6 2 3 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 57545859858945 0 2 11 10 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 3596624658945 0 2 10 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 140960917334305 0 1 9 8 6 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 158910941274145 0 1 5 4 7 6 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_0 G b0_3))
                          · exact Or.inr (fast10 70740379478305 0 1 5 11 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 105776547342625 0 1 9 8 6 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 57545859858945 0 2 11 10 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 148721839221025 0 1 8 9 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 57545985688065 0 2 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · exact Or.inr (fast10 141245455313185 0 1 5 7 6 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 97044793829665 0 1 8 9 11 4 5 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))

theorem b910_85 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (_b1_9 : G.blue 1 9) (b0_3 : G.blue 0 3) (r7_8 : G.red 7 8) (r2_4 : G.red 2 4) (b9_10 : G.blue 9 10) (r2_11 : G.red 2 11) (_b1_10 : G.blue 1 10) (r5_9 : G.red 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e56 G with r8_10|b8_10
  · rcases e19 G with r1_11|b1_11
    · exact Or.inl (fast9 57197690714145 0 1 11 10 8 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
    · rcases e23 G with r2_7|b2_7
      · exact Or.inl (fast9 167568741761280 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 57197816513025 0 2 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
        · exact Or.inr (fast10 5787592206625 0 1 8 9 10 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
  · rcases e51 G with r6_11|b6_11
    · exact Or.inl (fast9 53284782539265 0 2 11 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
    · rcases e23 G with r2_7|b2_7
      · rcases e24 G with r2_8|b2_8
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 508157309985 0 1 3 2 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 508207629345 0 1 6 2 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · rcases e5 G with r0_7|b0_7
              · rcases e28 G with r3_4|b3_4
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53294376748065 0 1 11 2 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150931059640065 0 4 5 9 8 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 517885735425 0 2 3 6 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 57682761941505 0 2 11 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 371787532065 0 1 4 5 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 517818630945 0 1 2 3 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 589575893505 0 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 149097189229345 0 1 2 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 169904615793505 0 3 2 5 4 1 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 8132675018785 0 1 5 4 8 9 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                        · exact Or.inr (fast10 134730275356705 0 1 5 4 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 507972760065 0 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 113610534264865 0 1 6 8 9 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 167487356739840 2 3 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                · exact Or.inr (fast10 146744691392545 0 1 5 4 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 361723529505 0 1 7 8 9 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
          · exact Or.inr (fast10 95074268522785 0 1 7 6 11 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 111340702181665 0 1 8 9 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))

theorem b910_86 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (_b1_9 : G.blue 1 9) (b0_3 : G.blue 0 3) (r7_8 : G.red 7 8) (r2_4 : G.red 2 4) (b9_10 : G.blue 9 10) (r2_11 : G.red 2 11) (_b1_10 : G.blue 1 10) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e56 G with r8_10|b8_10
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 57197690714145 0 1 11 10 8 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
      · rcases e37 G with r4_7|b4_7
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 113903690330625 0 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 130038859641345 0 2 3 9 8 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 57197816513025 0 2 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e23 G with r2_7|b2_7
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 113285215629825 0 2 3 7 6 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 111276278219265 0 2 9 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                    · exact Or.inr (fast10 130305018341665 0 1 8 4 5 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 5787592206625 0 1 8 9 10 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
        · rcases e30 G with r3_6|b3_6
          · rcases e4 G with r0_6|b0_6
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903690330625 0 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 130038859641345 0 2 3 9 8 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 94590366516225 0 4 5 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 129764971579425 0 1 6 7 8 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                    · exact Or.inr (fast10 149053675773985 0 1 6 7 4 5 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_0 G b0_3))
            · exact Or.inr (fast10 94848354353185 0 1 8 9 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 5787626217505 0 1 8 9 10 5 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
    · rcases e21 G with r2_5|b2_5
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 52777976424225 0 1 11 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e41 G with r4_11|b4_11
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 88615748370945 0 2 5 4 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 141035569754625 0 2 3 9 8 7 6 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e50 G with r6_10|b6_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 129743530309665 0 1 3 7 6 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 57756120318465 0 2 11 10 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e24 G with r2_8|b2_8
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 106142454063360 2 3 7 5 4 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_2 G r2_8))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 148434976326945 0 1 7 3 2 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 148658851480065 0 2 9 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 75868291019265 0 2 3 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 167470244995105 0 1 7 6 9 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                            · exact Or.inr (fast10 4834106321185 0 1 5 10 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 113627658234145 0 1 5 4 9 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e30 G with r3_6|b3_6
                          · rcases e14 G with r1_6|b1_6
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 148435731305505 0 1 6 2 3 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 434924750625 0 1 6 7 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 57725709429025 0 1 11 10 7 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 148658851480065 0 2 9 8 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · exact Or.inr (fast10 7178019711265 0 1 6 7 5 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 94848068657185 0 1 8 9 11 10 5 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                        · exact Or.inr (fast10 94847917664545 0 1 8 9 11 10 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · rcases e23 G with r2_7|b2_7
                  · rcases e37 G with r4_7|b4_7
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 105554282886945 0 1 3 7 6 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150857874604545 0 2 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 92360965435905 0 2 3 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 371305546785 0 1 6 2 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 132166177063425 0 2 9 8 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 150784613679360 2 9 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10))
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 88186257211905 0 2 9 8 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 61933435201825 0 1 11 8 9 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 111566073932065 0 1 5 4 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e26 G with r2_10|b2_10
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 150785145196800 2 9 8 4 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10))
                                  · exact Or.inr (fast10 11293775245345 0 1 3 9 8 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 9085589170465 0 1 8 9 5 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 9523676065825 0 1 3 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e15 G with r1_7|b1_7
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150634021389345 0 1 7 2 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 129743312213025 0 1 7 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 516302652705 0 1 7 3 2 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 131942301910305 0 1 7 3 2 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 87987581290785 0 1 7 6 11 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 111630498441505 0 1 5 4 10 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 130313606179105 0 1 5 4 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e40 G with r4_10|b4_10
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 131942520018465 0 1 6 7 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 148795803705600 2 3 7 8 9 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                    · exact Or.inr (fast10 6048193161505 0 1 7 6 10 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 6048194144545 0 1 7 6 10 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 6185632106785 0 1 7 6 10 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 7178051168545 0 1 5 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 8350862712865 0 1 5 4 7 6 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                  · exact Or.inr (fast10 6895690623265 0 1 5 9 8 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
          · rcases e26 G with r2_10|b2_10
            · rcases e25 G with r2_9|b2_9
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150931173933825 0 4 2 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 150784613679360 2 9 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 434924750625 0 1 6 7 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 134729958817825 0 1 6 7 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 95137824024865 0 1 5 4 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 97199408326945 0 1 5 4 11 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
      · rcases e39 G with r4_9|b4_9
        · rcases e41 G with r4_11|b4_11
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 57756120318465 0 2 11 10 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e15 G with r1_7|b1_7
              · rcases e43 G with r5_7|b5_7
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150634016163105 0 1 7 3 2 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 88511559071265 0 1 7 6 11 2 3 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 580727162145 0 1 7 3 2 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 105554043570465 0 1 7 5 4 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 169904715093025 0 1 5 2 3 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11440051213345 0 1 5 2 3 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 5787309091105 0 1 8 9 10 6 7 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 6005245126945 0 1 7 6 10 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 111338446104865 0 1 8 9 10 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 92784187386145 0 1 8 10 11 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
  · rcases e23 G with r2_7|b2_7
    · rcases e43 G with r5_7|b5_7
      · rcases e30 G with r3_6|b3_6
        · rcases e56 G with r8_10|b8_10
          · exact Or.inl (fast9 167157498650880 2 3 6 4 5 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
          · rcases e25 G with r2_9|b2_9
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 52778546844705 0 1 11 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150634253936385 0 4 5 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e37 G with r4_7|b4_7
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 371255227425 0 1 3 2 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 371305546785 0 1 6 2 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 57176593355265 0 2 11 10 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 361717397025 0 1 7 8 9 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 151068009242880 2 3 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 224790147585 0 2 9 8 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 76373168791585 0 1 6 11 10 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                              · exact Or.inr (fast10 97200277334305 0 1 7 6 11 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 361717397025 0 1 7 8 9 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                        · exact Or.inr (fast10 99545337167905 0 1 7 6 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 134730275356705 0 1 5 4 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
            · rcases e15 G with r1_7|b1_7
              · rcases e41 G with r4_11|b4_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150633999455265 0 1 7 2 3 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 653741478945 0 1 7 2 3 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 516302656545 0 1 7 2 3 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 113250507524385 0 1 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 297275918625 0 1 7 9 8 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 92910715447585 0 1 5 10 11 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 123696504416545 0 1 5 4 7 6 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 130313606179105 0 1 5 4 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 95137824024865 0 1 5 4 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 95108635601185 0 1 7 6 11 10 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · rcases e40 G with r4_10|b4_10
          · rcases e38 G with r4_8|b4_8
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57176490346785 0 1 11 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 57829325341185 0 2 11 10 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e37 G with r4_7|b4_7
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 167350454657280 2 3 9 8 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 581482140705 0 1 6 2 3 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e56 G with r8_10|b8_10
                          · exact Or.inl (fast9 167568958890240 2 3 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e55 G with r7_11|b7_11
                              · rcases e24 G with r2_8|b2_8
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150634439599905 0 1 4 5 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 516843309345 0 1 4 5 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · rcases e21 G with r2_5|b2_5
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 581437043745 0 1 3 2 5 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 148435416344865 0 1 4 5 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 148435516983585 0 1 4 5 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                            · rcases e44 G with r5_8|b5_8
                                              · exact Or.inl (fast9 298238314785 0 1 4 9 8 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e15 G with r1_7|b1_7
                                                · exact Or.inl (fast9 148795652704545 0 1 7 8 9 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 95211714813985 0 1 7 6 11 10 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 132667348636705 0 1 5 2 3 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 93084930045985 0 1 5 10 11 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 130041026486305 0 1 5 9 8 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                            · exact Or.inr (fast10 148803592364065 0 1 4 5 9 8 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_0 G b0_3))
                      · exact Or.inr (fast10 148721990213665 0 1 8 9 4 5 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_0 G b0_3))
                  · exact Or.inr (fast10 5787626217505 0 1 8 9 10 5 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
            · exact Or.inr (fast10 148868015890465 0 1 5 4 8 9 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_0 G b0_3))
          · exact Or.inr (fast10 148721989230625 0 1 8 9 5 4 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_0 G b0_3))
      · rcases e34 G with r3_10|b3_10
        · rcases e25 G with r2_9|b2_9
          · rcases e32 G with r3_8|b3_8
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 167152948834560 2 5 4 6 7 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11))
              · exact Or.inr (fast10 88250681174305 0 1 8 9 11 6 7 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 113839268995105 0 1 5 7 6 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
          · exact Or.inr (fast10 113800614291745 0 1 5 7 6 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 150922589151265 0 1 8 9 5 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
    · exact Or.inr (fast10 111327820425505 0 1 5 9 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))

theorem b910_87 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (b0_3 : G.blue 0 3) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e27 G with r2_11|b2_11
    · rcases e37 G with r4_7|b4_7
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 57176836634145 0 1 11 10 6 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
        · rcases e42 G with r5_6|b5_6
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3300486711585 0 1 10 6 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 7113624072705 0 2 3 7 6 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 653999419905 0 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 148434976326945 0 1 7 3 2 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 94558126421025 0 1 3 2 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 167349229789440 2 3 9 8 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 92361175168545 0 1 6 10 11 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 57176308150785 0 2 11 10 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 132376320581665 0 1 6 7 8 9 11 10 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_0 G b0_3))
                        · exact Or.inr (fast10 6958660233505 0 1 7 8 9 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e43 G with r5_7|b5_7
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 131942623368705 0 4 5 7 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · exact Or.inr (fast10 95075983163425 0 1 5 4 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e4 G with r0_6|b0_6
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 369527043105 0 1 3 2 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 57176341697025 0 2 11 10 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 93086981435425 0 1 3 10 11 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 151321703821345 0 1 3 6 7 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 95075983163425 0 1 5 4 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 53357994879265 0 1 11 4 5 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 95073399515425 0 1 5 4 11 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · rcases e25 G with r2_9|b2_9
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 94781464707585 0 2 9 8 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 57608522760705 0 2 11 10 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 589608333825 0 2 3 7 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 443548250625 0 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 94558126421025 0 1 3 2 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 167539011559680 2 3 7 5 4 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_2 G r2_11))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e24 G with r2_8|b2_8
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 434723423265 0 1 7 2 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e26 G with r2_10|b2_10
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 129743538696705 0 2 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 167126965236225 0 2 3 7 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e34 G with r3_10|b3_10
                                                  · exact Or.inl (fast9 57176341697025 0 2 11 10 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 151140709015585 0 1 7 5 4 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 132375190481185 0 1 5 4 8 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 76106827278625 0 1 9 11 10 5 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 149096843195425 0 1 3 2 7 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 149096910303265 0 1 3 6 7 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 94559200162305 0 2 3 7 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 298551178785 0 1 6 9 8 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 95220556890145 0 1 6 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 113627658234145 0 1 5 4 9 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 92801362077985 0 1 5 10 11 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 94559200162305 0 2 3 7 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150634505594625 0 4 5 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 169897752789025 0 1 5 4 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 130305018341665 0 1 8 4 5 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · rcases e34 G with r3_10|b3_10
            · rcases e24 G with r2_8|b2_8
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 3888362430720 2 3 10 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                · rcases e21 G with r2_5|b2_5
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3299986720545 0 1 10 3 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 113250637792545 0 1 7 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 94783603802625 0 2 9 8 11 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 7186640236800 2 5 4 7 6 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_2 G r2_8))
                              · exact Or.inr (fast10 130396084805665 0 1 7 6 5 10 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                          · exact Or.inr (fast10 130293005592865 0 1 7 6 5 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 53074647949345 0 1 11 9 8 7 6 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                  · exact Or.inr (fast10 53074647361825 0 1 11 9 8 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 57210949380385 0 1 11 10 5 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 151141311619105 0 1 5 6 7 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
      · rcases e34 G with r3_10|b3_10
        · rcases e21 G with r2_5|b2_5
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 94560301773825 0 4 5 2 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
            · exact Or.inr (fast10 94848354353185 0 1 8 9 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e55 G with r7_11|b7_11
            · rcases e48 G with r6_8|b6_8
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 108853665023265 0 1 10 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e20 G with r2_4|b2_4
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 59374786148385 0 1 11 7 6 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
                    · exact Or.inr (fast10 53074530380065 0 1 11 9 8 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 94845770705185 0 1 8 9 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 225041688865 0 1 9 8 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 88250312534305 0 1 8 9 11 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 151141244772385 0 1 5 4 7 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
    · rcases e43 G with r5_7|b5_7
      · rcases e38 G with r4_8|b4_8
        · rcases e30 G with r3_6|b3_6
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 7113624072705 0 2 3 7 6 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
            · rcases e14 G with r1_6|b1_6
              · rcases e41 G with r4_11|b4_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3300490044705 0 1 10 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 516520760865 0 1 6 7 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 70370680211745 0 1 6 11 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 113813496047905 0 1 8 7 6 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 146522816096545 0 1 8 9 10 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 148868985563425 0 1 6 7 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 92803660029985 0 1 5 10 11 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
        · exact Or.inr (fast10 148657414711585 0 1 9 8 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 148658756561185 0 1 9 8 7 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
  · rcases e20 G with r2_4|b2_4
    · rcases e27 G with r2_11|b2_11
      · rcases e40 G with r4_10|b4_10
        · rcases e25 G with r2_9|b2_9
          · rcases e28 G with r3_4|b3_4
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 130396079857920 2 3 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 131942520018465 0 1 6 7 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                · rcases e29 G with r3_5|b3_5
                  · rcases e23 G with r2_7|b2_7
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 52778261640225 0 1 11 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3300553681185 0 1 10 4 5 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 580631546145 0 1 7 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 516554307105 0 1 3 7 6 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 167633446314240 2 3 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 225643426305 0 2 9 8 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e24 G with r2_8|b2_8
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 73668982567425 0 2 10 11 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 167495973945600 2 6 7 3 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_2 G r2_11))
                                              · exact Or.inr (fast10 93013794660385 0 1 5 10 11 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 130122916298785 0 1 5 4 9 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 111568654185505 0 1 3 2 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 111566942939425 0 1 7 6 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 113272305002785 0 1 6 7 8 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 654281164545 0 4 5 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 76106827278625 0 1 9 11 10 5 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 167836168486945 0 1 5 4 8 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 92803509037345 0 1 5 10 11 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 132376320581665 0 1 6 7 8 9 11 10 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_0 G b0_3))
            · exact Or.inr (fast10 7921371553825 0 1 9 8 7 6 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
          · exact Or.inr (fast10 4979564783905 0 1 5 10 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · rcases e21 G with r2_5|b2_5
          · rcases e33 G with r3_9|b3_9
            · rcases e24 G with r2_8|b2_8
              · rcases e29 G with r3_5|b3_5
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 57608405348865 0 2 11 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 436093481985 0 4 5 2 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 111568657580065 0 1 5 4 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 92803509037345 0 1 5 10 11 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 7921372536865 0 1 9 8 7 6 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
              · exact Or.inr (fast10 5533901039905 0 1 5 4 10 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 6152376328225 0 1 5 4 10 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · exact Or.inr (fast10 6611121187105 0 1 8 7 6 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 148658850933025 0 1 9 8 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 6611120204065 0 1 8 7 6 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))

theorem b910_88 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (b2_6 : G.blue 2 6) (r3_8 : G.red 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 94577193726465 0 2 3 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
    · rcases e53 G with r7_9|b7_9
      · rcases e28 G with r3_4|b3_4
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57176047978785 0 1 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e47 G with r5_11|b5_11
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 130087052194305 0 2 3 7 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 130031486050305 0 3 8 9 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 130031486050560 2 3 8 9 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                  · exact Or.inr (fast10 94845770705185 0 1 8 9 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
            · rcases e20 G with r2_4|b2_4
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 370491881505 0 1 6 7 9 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_0 G r0_4))
                · rcases e29 G with r3_5|b3_5
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3299700279585 0 1 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167127751668225 0 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 207323826465 0 1 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 362395744545 0 1 3 8 9 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e38 G with r4_8|b4_8
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 167561441583360 2 3 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_2 G r2_11))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 517095371265 0 2 3 5 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 654282535425 0 2 3 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 149160009413665 0 1 3 2 6 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 362765955585 0 2 3 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 176364335936545 0 1 3 2 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 185819168453665 0 1 3 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 362505845025 0 1 3 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                          · exact Or.inr (fast10 149096910299920 1 3 2 6 7 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 653707802145 0 1 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 149096088228880 1 7 6 2 3 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 149159975867425 0 1 6 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · rcases e15 G with r1_7|b1_7
                · rcases e4 G with r0_6|b0_6
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 6959860888065 0 2 3 8 9 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 434755878945 0 1 7 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e55 G with r7_11|b7_11
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 297167054625 0 1 7 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 6822421942305 0 1 9 8 3 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 150633965774625 0 1 7 6 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 443254409505 0 1 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 362515280385 0 2 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 75867208780065 0 1 7 11 10 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 94845891315745 0 1 8 9 11 10 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 297259206945 0 1 7 9 8 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 169904715334945 0 1 5 4 2 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 111338445121825 0 1 8 9 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 5788163049505 0 1 8 9 10 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 132604517090320 1 5 4 2 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 362515280385 0 2 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 94845773903905 0 1 8 9 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 94845938436385 0 1 8 9 11 10 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_0 G b0_6))
                · exact Or.inr (fast10 149096088536080 1 7 6 2 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
        · rcases e4 G with r0_6|b0_6
          · rcases e15 G with r1_7|b1_7
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 111051907019265 0 2 3 7 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e55 G with r7_11|b7_11
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 76309489289505 0 1 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 414251780385 0 1 6 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 4841820686625 0 1 6 10 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 149095597688080 1 5 4 3 2 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 149095534904080 1 6 2 3 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 141400895341840 1 5 4 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 167169312052240 1 7 6 2 3 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_1 G b1_8))
          · exact Or.inr (fast10 75879361775905 0 1 8 11 10 5 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_0 G b0_6))
      · rcases e35 G with r3_11|b3_11
        · rcases e11 G with r1_3|b1_3
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 75868030908705 0 1 3 11 10 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e8 G with r0_10|b0_10
              · rcases e4 G with r0_6|b0_6
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 150634258378785 0 1 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 3806423765025 0 1 10 7 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 9897875223585 0 1 3 2 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 75868316185185 0 2 3 11 10 1 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 149096088536080 1 7 6 2 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 169841883546640 1 5 4 2 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 94845938436385 0 1 8 9 11 10 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 169876529612065 0 1 5 4 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 151076894417680 1 3 2 6 7 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_1 G b1_5))
        · exact Or.inr (fast10 74330971067920 1 5 10 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
  · rcases e29 G with r3_5|b3_5
    · rcases e20 G with r2_4|b2_4
      · rcases e17 G with r1_9|b1_9
        · exact Or.inl (fast9 225066899745 0 1 9 8 3 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
        · rcases e11 G with r1_3|b1_3
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 362505845025 0 1 3 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e35 G with r3_11|b3_11
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73669007661345 0 1 10 11 3 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e28 G with r3_4|b3_4
                  · rcases e38 G with r4_8|b4_8
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 76308684486945 0 1 3 11 10 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 443539798305 0 1 3 7 6 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 654532964865 0 2 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 52778009839905 0 1 11 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 92360705325345 0 1 3 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e24 G with r2_8|b2_8
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 370181490465 0 1 7 3 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 515451939105 0 1 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 129743530244385 0 1 3 7 6 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                                              · rcases e56 G with r8_10|b8_10
                                                · exact Or.inl (fast9 113284061935905 0 1 3 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                                · rcases e1 G with r0_3|b0_3
                                                  · rcases e8 G with r0_10|b0_10
                                                    · exact Or.inl (fast9 150650279638305 0 1 3 8 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e39 G with r4_9|b4_9
                                                      · exact Or.inl (fast9 516554111265 0 1 3 7 6 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                      · rcases e6 G with r0_8|b0_8
                                                        · exact Or.inl (fast9 39820081185 0 1 3 7 6 4 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_0 G r0_8))
                                                        · exact Or.inr (fast10 151021623181345 0 1 5 4 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 4833854662945 0 1 5 10 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 26936424225 0 1 3 7 6 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 95285866135585 0 1 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 93086557407265 0 1 5 10 11 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_0 G b0_9))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 92360705325345 0 1 3 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 93047902738465 0 1 5 10 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 18631571745 0 1 3 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                · exact Or.inr (fast10 5126164076065 0 1 5 10 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e9 G with r0_11|b0_11
                              · rcases e56 G with r8_10|b8_10
                                · exact Or.inl (fast9 167156990226465 0 1 3 7 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 167127499887105 0 2 4 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 167126925457185 0 1 3 7 6 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 371917796385 0 1 3 2 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e6 G with r0_8|b0_8
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 371921989665 0 1 3 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                                              · rcases e55 G with r7_11|b7_11
                                                · exact Or.inl (fast9 92360705325345 0 1 3 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                                · rcases e33 G with r3_9|b3_9
                                                  · exact Or.inl (fast9 167560146612225 0 7 6 4 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 74330148996880 1 5 10 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                                            · exact Or.inr (fast10 149097192358945 0 1 5 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                          · rcases e55 G with r7_11|b7_11
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 71023022518305 0 1 3 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e57 G with r8_11|b8_11
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 105584590555425 0 1 4 6 7 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 8386330715425 0 1 4 5 2 3 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                                                · exact Or.inr (fast10 149161616868385 0 1 5 2 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 111714114749200 1 5 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                                    · exact Or.inr (fast10 4833854662945 0 1 5 10 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 186106679133985 0 1 8 9 7 6 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 94848605489185 0 1 8 9 11 10 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e4 G with r0_6|b0_6
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 130103149934625 0 1 3 8 9 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 123147605325345 0 1 3 5 4 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 75866461201185 0 1 2 11 10 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 111567205630480 1 2 6 7 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                            · exact Or.inr (fast10 11357623916560 1 5 4 8 9 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_1 G b1_10))
                        · exact Or.inr (fast10 132377774129185 0 1 5 4 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 169687298279440 1 5 4 8 9 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 169876528514320 1 5 4 3 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 74330971067920 1 5 10 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
          · rcases e44 G with r5_8|b5_8
            · rcases e39 G with r4_9|b4_9
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 369425156385 0 1 6 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e6 G with r0_8|b0_8
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 39535867425 0 1 7 6 4 2 3 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_0 G r0_8))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 589858025985 0 2 3 5 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 149096910299920 1 3 2 6 7 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                  · exact Or.inr (fast10 149097189225505 0 1 3 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 7259911889680 1 3 2 6 7 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 130332202378000 1 3 2 6 7 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_1 G b1_5))
      · exact Or.inr (fast10 149097191506960 1 5 4 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
    · exact Or.inr (fast10 149097191322640 1 5 3 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))

theorem b910_89 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (b2_6 : G.blue 2 6) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e8 G with r0_10|b0_10
    · rcases e55 G with r7_11|b7_11
      · rcases e29 G with r3_5|b3_5
        · exact Or.inl (fast9 150635077251585 0 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e4 G with r0_6|b0_6
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 150635010024705 0 6 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e40 G with r4_10|b4_10
              · rcases e57 G with r8_11|b8_11
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 132311568433185 0 1 7 3 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 151076279960865 0 1 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 70803500040225 0 1 7 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 98081601749025 0 1 9 8 11 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 131967971050785 0 1 7 3 2 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 111052620794145 0 1 4 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 148473882489345 0 2 3 7 6 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 111574664845345 0 1 4 5 10 11 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 509645903905 0 1 4 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e12 G with r1_4|b1_4
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 151076884119585 0 1 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 57176584718625 0 1 11 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186253272171280 1 5 2 3 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 149095598671120 1 4 5 3 2 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 132356550710305 0 1 5 2 3 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · rcases e7 G with r0_9|b0_9
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 76519950385185 0 1 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 74321456424705 0 4 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 95177557881345 0 2 3 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 111052604082465 0 1 6 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e54 G with r7_10|b7_10
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 92359788824865 0 1 7 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 76519943135265 0 1 7 11 10 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 60474297583905 0 1 11 7 6 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 111705388757505 0 2 3 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 92360714760705 0 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 151139959985185 0 1 6 2 3 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 111705388757505 0 2 3 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 111568656286480 1 5 2 3 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                                · exact Or.inr (fast10 132377772835600 1 5 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                              · exact Or.inr (fast10 149095534904080 1 6 2 3 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 92387585062945 0 1 5 10 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 150635022673185 0 1 6 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 149159975867425 0 1 6 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 167825854842145 0 1 8 3 2 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
              · rcases e43 G with r5_7|b5_7
                · rcases e7 G with r0_9|b0_9
                  · rcases e14 G with r1_6|b1_6
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 113903912812545 0 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 105555051186465 0 1 6 4 5 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 27704723745 0 1 6 4 5 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 435024310785 0 2 3 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 150634289836545 0 2 3 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 654720709665 0 1 3 2 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 371255227425 0 1 3 2 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 111052562445345 0 1 3 2 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e53 G with r7_9|b7_9
                                                · rcases e24 G with r2_8|b2_8
                                                  · exact Or.inl (fast9 23244321825 0 1 3 2 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                  · rcases e3 G with r0_5|b0_5
                                                    · rcases e27 G with r2_11|b2_11
                                                      · exact Or.inl (fast9 87962699707425 0 1 3 2 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                      · rcases e33 G with r3_9|b3_9
                                                        · exact Or.inl (fast9 298122227745 0 1 3 9 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                        · exact Or.inr (fast10 93020504688400 1 5 4 10 11 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                                                    · exact Or.inr (fast10 131954391991585 0 1 8 3 2 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 111714366403600 1 5 3 2 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
                                              · exact Or.inr (fast10 149096654636560 1 5 4 7 6 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                        · exact Or.inr (fast10 113610478627105 0 1 5 8 9 11 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 95219500917520 1 3 2 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 5526166730785 0 1 5 4 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 111568657588480 2 3 5 4 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                    · exact Or.inr (fast10 92801528465680 1 5 4 10 11 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_1 G b1_6))
                  · exact Or.inr (fast10 167825853859105 0 1 8 3 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                · exact Or.inr (fast10 94848355344640 2 3 8 9 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
          · exact Or.inr (fast10 92801529317665 0 1 5 10 11 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
      · rcases e33 G with r3_9|b3_9
        · rcases e40 G with r4_10|b4_10
          · rcases e4 G with r0_6|b0_6
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 132311568433185 0 1 7 3 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 370331369505 0 1 7 3 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e39 G with r4_9|b4_9
                  · rcases e6 G with r0_8|b0_8
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 113250654504225 0 1 7 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 95147216289825 0 1 7 3 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 150909699182625 0 1 4 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 589283292705 0 1 7 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 7078978881825 0 1 7 6 4 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 132604517090320 1 5 4 2 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 92403657775120 1 4 5 10 11 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_1 G b1_8))
                    · exact Or.inr (fast10 92403657644065 0 1 5 10 11 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 148724422877440 2 3 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
            · exact Or.inr (fast10 92801529317665 0 1 5 10 11 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 92403656792080 1 5 4 10 11 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_1 G b1_8))
        · exact Or.inr (fast10 74330148996880 1 5 10 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
    · rcases e37 G with r4_7|b4_7
      · rcases e53 G with r7_9|b7_9
        · rcases e42 G with r5_6|b5_6
          · rcases e20 G with r2_4|b2_4
            · rcases e55 G with r7_11|b7_11
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 92360713777665 0 2 3 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 297266579745 0 1 7 9 8 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 76373914290465 0 1 7 11 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 73668722395425 0 1 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 507684325665 0 1 7 6 5 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 70803341674785 0 1 7 11 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 507762984225 0 1 7 3 2 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 76279424977185 0 1 7 11 10 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 75867259172385 0 1 7 11 10 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 75867208780065 0 1 7 11 10 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e29 G with r3_5|b3_5
                                              · rcases e6 G with r0_8|b0_8
                                                · exact Or.inl (fast9 589220501025 0 1 7 5 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                                · rcases e52 G with r7_8|b7_8
                                                  · exact Or.inl (fast9 361590327585 0 1 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 75867115391265 0 1 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 5543061382945 0 1 5 4 10 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                              · exact Or.inr (fast10 169904715089185 0 1 5 3 2 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 11649112110625 0 1 5 7 6 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 6960685545505 0 1 5 8 9 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 113610645866785 0 1 5 8 9 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167607609476385 0 1 7 3 2 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 11648072177185 0 1 5 4 3 2 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 176574816343585 0 1 5 4 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 11364604352545 0 1 5 4 9 8 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
              · rcases e33 G with r3_9|b3_9
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 370180376865 0 1 7 3 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · exact Or.inr (fast10 169344238638625 0 1 5 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169614818432545 0 1 8 9 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169904614696225 0 1 5 4 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169904681542945 0 1 5 6 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169889411122465 0 1 8 3 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 11009990870305 0 1 8 3 2 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_0 G b0_10))
  · exact Or.inr (fast10 74039483725840 1 5 10 11 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_90 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (b0_4 : G.blue 0 4) (r3_8 : G.red 3 8) (r6_10 : G.red 6 10) (r7_9 : G.red 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e45 G with r5_9|b5_9
    · exact Or.inl (fast9 167401573720320 2 3 7 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11))
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 443791149345 0 1 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 57691695256065 0 2 11 10 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
        · rcases e20 G with r2_4|b2_4
          · rcases e54 G with r7_10|b7_10
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 167140636565760 2 3 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 113538937463040 2 3 8 9 7 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4))
                · rcases e49 G with r6_9|b6_9
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 4841820686625 0 1 6 10 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e56 G with r8_10|b8_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 6894355226880 2 3 7 9 8 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                        · exact Or.inr (fast10 88404444358945 0 1 6 7 11 9 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 97200539041825 0 1 6 7 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132230862733345 0 1 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e4 G with r0_6|b0_6
              · rcases e48 G with r6_8|b6_8
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 370599801345 0 2 3 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 132148778522145 0 1 9 7 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 158626941968640 2 3 7 9 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e14 G with r1_6|b1_6
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 131968289233185 0 1 6 7 3 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 150930352185600 2 3 7 9 8 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3815692588065 0 1 10 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                      · rcases e10 G with r1_2|b1_2
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 443867480865 0 1 2 3 7 9 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_0 G r0_5))
                                          · rcases e51 G with r6_11|b6_11
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 435830145825 0 1 2 3 8 9 7 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) r5_6 (r6_0 G r0_6))
                                              · rcases e24 G with r2_8|b2_8
                                                · rcases e19 G with r1_11|b1_11
                                                  · exact Or.inl (fast9 53293715837985 0 1 11 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                  · rcases e9 G with r0_11|b0_11
                                                    · exact Or.inl (fast9 158773532443425 0 1 2 3 7 9 8 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_0 G r0_11))
                                                    · rcases e49 G with r6_9|b6_9
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 151046869500705 0 1 2 3 7 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                        · rcases e21 G with r2_5|b2_5
                                                          · rcases e28 G with r3_4|b3_4
                                                            · exact Or.inl (fast9 509104902945 0 1 2 4 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                            · exact Or.inr (fast10 94847650865185 0 1 8 9 11 10 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                                          · exact Or.inr (fast10 94847650277665 0 1 8 9 11 10 7 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 186253526106145 0 1 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 129778078427425 0 1 4 5 7 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 97046775857185 0 1 8 9 11 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 132375197131585 0 3 2 1 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 111630499424545 0 1 4 5 10 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 94847786156065 0 1 8 9 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 111567204646945 0 1 6 7 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 94560017688865 0 1 4 5 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 132375191464225 0 1 4 5 8 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 130306432172065 0 1 8 6 7 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 132377773998145 0 4 5 1 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 94845770705185 0 1 8 9 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
  · rcases e34 G with r3_10|b3_10
    · rcases e33 G with r3_9|b3_9
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 57657335515425 0 1 11 10 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 362515280385 0 2 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e48 G with r6_8|b6_8
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 443791149345 0 1 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 150857059799040 3 7 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 7993840142625 0 1 7 9 8 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e4 G with r0_6|b0_6
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3807639520545 0 1 10 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167496325804545 0 2 3 7 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 74257669628160 2 3 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 132303934206465 0 2 3 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 509109154305 0 2 3 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 515501275425 0 1 3 5 4 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 10111518408960 2 8 9 7 6 4 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_2 G r2_10))
                                          · exact Or.inr (fast10 182072260375585 0 1 3 2 10 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 123734585923105 0 1 7 6 3 2 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 150995860652065 0 1 4 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 150930352185600 2 3 7 9 8 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 132303934206465 0 2 3 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e22 G with r2_6|b2_6
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 132311987270145 0 2 3 7 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                        · rcases e25 G with r2_9|b2_9
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 6822706574625 0 1 9 8 2 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e30 G with r3_6|b3_6
                                              · rcases e56 G with r8_10|b8_10
                                                · rcases e14 G with r1_6|b1_6
                                                  · exact Or.inl (fast9 9239598749985 0 1 6 7 3 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                                  · rcases e23 G with r2_7|b2_7
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 9239967839265 0 1 3 2 7 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                                      · rcases e43 G with r5_7|b5_7
                                                        · exact Or.inl (fast9 362546737665 0 2 3 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                        · rcases e8 G with r0_10|b0_10
                                                          · rcases e10 G with r1_2|b1_2
                                                            · exact Or.inl (fast9 10412695241505 0 1 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                            · rcases e45 G with r5_9|b5_9
                                                              · exact Or.inl (fast9 10411074466305 0 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                              · rcases e40 G with r4_10|b4_10
                                                                · exact Or.inl (fast9 10258110493185 0 2 3 8 9 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 151075480552225 0 1 2 3 5 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 169325951613025 0 4 5 7 6 1 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 167126899516705 0 1 6 7 2 3 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 111274022831905 0 1 9 8 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 131942277862945 0 1 7 6 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 70803351308065 0 1 7 11 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 105897596192545 0 1 7 6 9 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 167126647858465 0 1 7 6 2 3 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                              · exact Or.inr (fast10 94845772924705 0 1 8 9 11 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 92803945332865 0 4 5 10 11 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8) b1_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e22 G with r2_6|b2_6
                        · rcases e29 G with r3_5|b3_5
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 207323826465 0 1 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 3734339864865 0 1 10 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 95148358963200 3 5 4 6 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_3 G r3_8))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 105555385727265 0 1 3 5 4 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e57 G with r8_11|b8_11
                                            · exact Or.inl (fast9 141181363172385 0 1 3 2 7 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 167539543913505 0 1 3 2 7 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e28 G with r3_4|b3_4
                                                  · rcases e44 G with r5_8|b5_8
                                                    · exact Or.inl (fast9 28040247585 0 1 3 4 5 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                    · rcases e42 G with r5_6|b5_6
                                                      · rcases e38 G with r4_8|b4_8
                                                        · exact Or.inl (fast9 443875341345 0 1 3 2 7 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                                                        · rcases e14 G with r1_6|b1_6
                                                          · rcases e6 G with r0_8|b0_8
                                                            · exact Or.inl (fast9 590395748385 0 1 3 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e1 G with r0_3|b0_3
                                                              · rcases e56 G with r8_10|b8_10
                                                                · exact Or.inl (fast9 9239967839265 0 1 3 2 7 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                                                · rcases e45 G with r5_9|b5_9
                                                                  · exact Or.inl (fast9 413817910305 0 1 3 2 7 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                                  · exact Or.inr (fast10 92939612718625 0 1 7 10 11 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                              · exact Or.inr (fast10 111566074915105 0 1 4 5 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                          · exact Or.inr (fast10 182073384435745 0 1 6 7 10 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 94572908250145 0 1 8 2 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 151139909846305 0 1 4 3 2 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 141107739035425 0 1 7 6 9 8 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 97047377477665 0 1 8 9 11 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 132376002429985 0 1 7 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 132375197135905 0 1 3 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 94577444796705 0 1 3 8 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 6960111958305 0 1 3 8 9 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 97264711893025 0 1 7 6 11 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 132375197135905 0 1 3 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 132376002429985 0 1 7 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e51 G with r6_11|b6_11
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 3734339864865 0 1 10 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · exact Or.inr (fast10 74036656375585 0 1 10 11 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 88404194793505 0 1 7 6 11 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 92801369085985 0 1 4 10 11 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 141245177005345 0 1 7 6 2 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 158910377907745 0 1 7 6 3 2 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_0 G b0_5))
            · rcases e15 G with r1_7|b1_7
              · rcases e37 G with r4_7|b4_7
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 443192477985 0 1 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 113250508507425 0 1 7 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 111081611626785 0 1 7 6 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 507616987425 0 1 7 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167126690583585 0 1 7 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 7697491921185 0 1 7 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 580693354785 0 1 7 6 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 53148200338465 0 1 11 2 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 131955699615265 0 1 8 6 7 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 130030140823585 0 1 8 9 5 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                · exact Or.inr (fast10 92803912302625 0 1 5 10 11 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
              · exact Or.inr (fast10 132376069537825 0 1 7 6 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132229168256545 0 1 8 9 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 97044796175905 0 1 8 9 11 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))

theorem b910_91 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (b0_4 : G.blue 0 4) (r3_8 : G.red 3 8) (r6_10 : G.red 6 10) (b7_9 : G.blue 7 9) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e17 G with r1_9|b1_9
    · rcases e45 G with r5_9|b5_9
      · exact Or.inl (fast9 208142698785 0 1 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 140962554730785 0 1 9 8 3 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
        · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · rcases e34 G with r3_10|b3_10
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 148435479259425 0 1 4 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 57176342680065 0 2 11 10 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e24 G with r2_8|b2_8
            · rcases e51 G with r6_11|b6_11
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 167413653315840 2 3 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 57829167747585 0 2 11 10 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 148456417028385 0 1 7 6 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 167350833926400 2 4 9 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 167144678641920 2 4 5 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 167632660865280 2 3 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 111091345670400 2 4 5 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_2 G r2_8))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 148434125613345 0 1 6 4 5 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 95211967086625 0 1 6 7 11 10 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e26 G with r2_10|b2_10
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 74320237175040 2 3 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 53148223829025 0 1 11 2 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 3670200579105 0 1 10 2 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 148730573513505 0 1 2 9 8 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                            · rcases e30 G with r3_6|b3_6
                                              · rcases e42 G with r5_6|b5_6
                                                · exact Or.inl (fast9 95210905432320 2 4 5 6 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9))
                                                · rcases e57 G with r8_11|b8_11
                                                  · exact Or.inl (fast9 94783636795905 0 2 9 8 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 130395213021985 0 1 2 3 5 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 517100684065 0 1 2 3 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 92803945332865 0 4 5 10 11 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8) b1_7 (b7_6 G) (b6_0 G b0_6))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 57176333244705 0 1 11 10 3 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e49 G with r6_9|b6_9
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 92398577721600 2 3 7 10 11 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_2 G r2_8))
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 167140605108480 2 3 8 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11))
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 148730472851745 0 1 6 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                · rcases e38 G with r4_8|b4_8
                                                  · exact Or.inl (fast9 92875279376640 2 3 7 10 11 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                                                  · exact Or.inr (fast10 589540517665 0 1 6 7 5 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 92772109027105 0 1 7 10 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                        · rcases e23 G with r2_7|b2_7
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 150655447998720 2 3 7 6 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 167152464503040 2 3 7 5 4 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11))
                                                · rcases e54 G with r7_10|b7_10
                                                  · rcases e41 G with r4_11|b4_11
                                                    · rcases e8 G with r0_10|b0_10
                                                      · exact Or.inl (fast9 150660020908545 0 2 3 7 6 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                      · exact Or.inr (fast10 169669268895265 0 1 7 6 9 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 167496015020065 0 1 7 6 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 92772109027105 0 1 7 10 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 57763021088545 0 1 11 10 5 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 289467434785 0 1 8 9 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 516278605345 0 1 7 6 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 94833693329185 0 1 7 9 11 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 653715465505 0 1 7 6 2 3 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e29 G with r3_5|b3_5
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 167495255466240 2 3 5 4 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 167136341602560 2 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 148434174949665 0 1 3 5 4 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 148434125613345 0 1 6 4 5 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 132356301398800 1 3 2 4 5 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 151115834340385 0 1 3 2 6 7 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                          · exact Or.inr (fast10 94845770828065 0 1 8 9 11 10 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 (b4_0 G b0_4))
                        · exact Or.inr (fast10 289216755745 0 1 8 9 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e11 G with r1_3|b1_3
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 148434174949665 0 1 3 5 4 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 148435227785505 0 1 3 7 6 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · exact Or.inr (fast10 92801369085985 0 1 4 10 11 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 132375197135905 0 1 3 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · rcases e21 G with r2_5|b2_5
        · rcases e37 G with r4_7|b4_7
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 167633463025920 2 3 7 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57176568006945 0 1 11 10 6 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e4 G with r0_6|b0_6
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 516627444225 0 2 3 7 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 371669103105 0 2 5 4 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 73669309654305 0 1 10 11 2 3 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 167139850133760 2 3 8 7 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 36395430945 0 1 3 2 5 4 7 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_7 r7_8 (r8_6 G r6_8) (r6_0 G r0_6))
                              · exact Or.inr (fast10 92773316964385 0 1 3 10 11 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e14 G with r1_6|b1_6
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 652890895905 0 1 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 73669309654305 0 1 10 11 2 3 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 150634485802785 0 1 6 4 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e42 G with r5_6|b5_6
                                          · rcases e56 G with r8_10|b8_10
                                            · exact Or.inl (fast9 148460963649825 0 1 6 7 3 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e12 G with r1_4|b1_4
                                                · exact Or.inl (fast9 579975996705 0 1 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                · rcases e40 G with r4_10|b4_10
                                                  · exact Or.inl (fast9 75868232124705 0 1 6 11 10 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e3 G with r0_5|b0_5
                                                    · exact Or.inl (fast9 19119236385 0 1 6 8 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                                    · rcases e15 G with r1_7|b1_7
                                                      · exact Or.inl (fast9 35321574945 0 1 7 4 5 2 3 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                                      · rcases e35 G with r3_11|b3_11
                                                        · exact Or.inl (fast9 158773215985920 2 5 4 7 6 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_2 G r2_11))
                                                        · rcases e20 G with r2_4|b2_4
                                                          · rcases e25 G with r2_9|b2_9
                                                            · rcases e10 G with r1_2|b1_2
                                                              · rcases e29 G with r3_5|b3_5
                                                                · exact Or.inl (fast9 579977110305 0 1 2 4 5 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                                · exact Or.inr (fast10 169686381002785 0 1 7 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 97199415968545 0 1 2 3 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 9157686687265 0 1 7 8 9 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 113902543393825 0 1 4 2 3 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 132367764815905 0 1 8 7 6 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 169888595771425 0 1 8 7 6 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 9085208131105 0 1 8 9 7 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 9085308792865 0 1 8 9 7 6 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 93013795274785 0 1 5 10 11 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                            · exact Or.inr (fast10 132376321196065 0 1 6 7 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 8810145674785 0 1 8 7 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 130305022907425 0 1 8 2 3 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 92941384286305 0 4 5 10 11 1 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
          · rcases e22 G with r2_6|b2_6
            · rcases e4 G with r0_6|b0_6
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 654532964865 0 2 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e10 G with r1_2|b1_2
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 433950573345 0 1 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 62079608312865 0 1 11 2 3 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 57210658912545 0 1 11 10 6 7 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                          · exact Or.inr (fast10 130305022907425 0 1 8 2 3 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e25 G with r2_9|b2_9
                          · rcases e30 G with r3_6|b3_6
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 76308834976545 0 1 2 11 10 9 8 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_6 (r6_0 G r0_6))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 442537181985 0 1 2 5 4 9 8 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_0 G r0_6))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 28072703265 0 1 4 5 2 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 3879764781345 0 1 10 6 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 150652000949025 0 1 2 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 5052578361600 2 5 4 10 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9))
                                            · rcases e57 G with r8_11|b8_11
                                              · rcases e3 G with r0_5|b0_5
                                                · exact Or.inl (fast9 105574718522145 0 1 2 3 8 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e11 G with r1_3|b1_3
                                                  · exact Or.inl (fast9 132310913528865 0 1 3 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                  · rcases e52 G with r7_8|b7_8
                                                    · exact Or.inl (fast9 131968658326305 0 1 2 3 7 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 92803516936225 0 1 3 10 11 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                              · rcases e42 G with r5_6|b5_6
                                                · rcases e1 G with r0_3|b0_3
                                                  · rcases e14 G with r1_6|b1_6
                                                    · exact Or.inl (fast9 515451950625 0 1 6 4 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 169841317445665 0 1 6 7 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 151076820262945 0 1 5 4 7 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 130032690921505 0 1 8 9 5 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 167814307804705 0 1 5 4 7 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                            · exact Or.inr (fast10 167814408466465 0 1 5 4 7 6 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                          · rcases e55 G with r7_11|b7_11
                            · rcases e1 G with r0_3|b0_3
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 6960111981345 0 1 2 8 9 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 442537181985 0 1 2 5 4 9 8 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_0 G r0_6))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 73667420067105 0 1 10 11 2 5 4 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_0 G r0_3))
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 131964631794465 0 1 2 3 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 57692417316385 0 1 11 10 3 2 9 8 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 167814408466465 0 1 5 4 7 6 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                              · exact Or.inr (fast10 57726245185825 0 1 11 10 5 4 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 113938238048545 0 1 5 4 7 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 130305022907425 0 1 8 2 3 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e57 G with r8_11|b8_11
                      · rcases e49 G with r6_9|b6_9
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 579975996705 0 1 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 158691366478080 2 3 7 8 9 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                            · exact Or.inr (fast10 6225561862945 0 1 2 3 10 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 6187058152225 0 1 2 3 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 111632911581985 0 1 2 3 10 11 8 9 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111740292973345 0 1 2 3 10 11 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 b7_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 94848354353185 0 1 8 9 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 9003419203105 0 1 9 7 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 94845772920865 0 1 8 9 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 132368016474145 0 1 8 6 7 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))

theorem b910_92 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (_r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (b0_4 : G.blue 0 4) (r3_8 : G.red 3 8) (r6_10 : G.red 6 10) (b7_9 : G.blue 7 9) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · rcases e23 G with r2_7|b2_7
    · rcases e11 G with r1_3|b1_3
      · rcases e33 G with r3_9|b3_9
        · rcases e51 G with r6_11|b6_11
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 111070119213345 0 1 3 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 6960111958305 0 1 3 8 9 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e29 G with r3_5|b3_5
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 94577444796705 0 1 3 8 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 6599339227425 0 1 3 5 4 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 19451427105 0 1 3 8 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 363042584865 0 1 3 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 363048483105 0 1 3 8 9 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 19450444065 0 1 3 8 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 73667370715425 0 1 10 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 105555386710305 0 1 3 4 5 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 94560265189665 0 1 3 4 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                              · rcases e5 G with r0_7|b0_7
                                                · rcases e48 G with r6_8|b6_8
                                                  · rcases e19 G with r1_11|b1_11
                                                    · exact Or.inl (fast9 52779047811105 0 1 11 6 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                                                    · rcases e17 G with r1_9|b1_9
                                                      · exact Or.inl (fast9 208429992225 0 1 9 3 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                      · rcases e12 G with r1_4|b1_4
                                                        · exact Or.inl (fast9 371632326945 0 1 4 3 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                        · rcases e25 G with r2_9|b2_9
                                                          · exact Or.inl (fast9 579926767905 0 1 3 4 5 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                          · rcases e35 G with r3_11|b3_11
                                                            · rcases e43 G with r5_7|b5_7
                                                              · exact Or.inl (fast9 298878185505 0 1 3 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                              · rcases e22 G with r2_6|b2_6
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · rcases e24 G with r2_8|b2_8
                                                                    · exact Or.inl (fast9 515502258465 0 1 3 4 5 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                                    · exact Or.inr (fast10 74176242779425 0 1 10 11 2 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                                  · exact Or.inr (fast10 167569310482465 0 1 5 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 141026704099105 0 1 8 9 7 6 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                            · exact Or.inr (fast10 150993874089505 0 1 5 8 9 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 148860690890785 0 1 8 6 7 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e49 G with r6_9|b6_9
                                                    · rcases e48 G with r6_8|b6_8
                                                      · rcases e19 G with r1_11|b1_11
                                                        · exact Or.inl (fast9 57174746618145 0 1 11 10 3 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                                        · rcases e12 G with r1_4|b1_4
                                                          · exact Or.inl (fast9 436056836385 0 1 4 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                                          · rcases e21 G with r2_5|b2_5
                                                            · exact Or.inl (fast9 360886778145 0 1 3 8 9 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                                            · exact Or.inr (fast10 113905221436705 0 1 4 5 2 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 130123167957025 0 1 5 4 9 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 130316441485345 0 1 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 123581932767265 0 1 5 4 8 9 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 97044796175905 0 1 8 9 11 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 130316189827105 0 1 5 4 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 130103153170465 0 1 5 8 9 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 148867864897825 0 1 5 4 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 151076887724065 0 1 5 6 7 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                    · exact Or.inr (fast10 132311896686625 0 1 6 7 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 111338447341345 0 1 8 9 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 132229168256545 0 1 8 9 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · rcases e56 G with r8_10|b8_10
        · rcases e51 G with r6_11|b6_11
          · rcases e37 G with r4_7|b4_7
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 92374386090240 2 3 8 10 11 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_2 G r2_7))
              · exact Or.inr (fast10 88375270454305 0 1 3 2 11 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 76529881522960 1 3 2 11 10 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 97199414981665 0 1 3 2 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 132230510413345 0 1 8 9 7 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 74330971071760 1 5 10 11 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))

theorem b910_93 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (b0_4 : G.blue 0 4) (r3_8 : G.red 3 8) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · rcases e43 G with r5_7|b5_7
    · rcases e22 G with r2_6|b2_6
      · rcases e55 G with r7_11|b7_11
        · rcases e17 G with r1_9|b1_9
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 225224001825 0 1 9 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 225763087905 0 1 9 8 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 225863749665 0 1 9 8 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                · exact Or.inr (fast10 94845880928545 0 1 8 9 11 10 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
          · rcases e58 G with r9_10|b9_10
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 130105573650945 0 2 3 8 9 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_0 G r0_7))
              · rcases e52 G with r7_8|b7_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3597437789985 0 1 10 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57545850915105 0 1 11 10 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 113839488303360 2 6 4 5 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 3596657107200 2 3 10 9 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6))
                        · exact Or.inr (fast10 148657418167585 0 1 9 8 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 148658860982305 0 1 9 8 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
            · rcases e28 G with r3_4|b3_4
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73668628023585 0 1 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 653964767745 0 2 6 7 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 52779083580705 0 1 11 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 363334152705 0 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 92373631115520 2 3 8 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 580630440225 0 1 7 5 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150633972068385 0 1 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e11 G with r1_3|b1_3
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 517896287265 0 1 3 2 6 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 18631571745 0 1 3 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 123146212837665 0 1 7 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e30 G with r3_6|b3_6
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e53 G with r7_9|b7_9
                                                  · rcases e37 G with r4_7|b4_7
                                                    · rcases e34 G with r3_10|b3_10
                                                      · rcases e44 G with r5_8|b5_8
                                                        · exact Or.inl (fast9 36867290145 0 1 3 2 6 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                                        · rcases e40 G with r4_10|b4_10
                                                          · exact Or.inl (fast9 148436569961505 0 1 3 2 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                          · rcases e47 G with r5_11|b5_11
                                                            · exact Or.inl (fast9 140739995907105 0 1 3 2 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                            · rcases e1 G with r0_3|b0_3
                                                              · rcases e54 G with r7_10|b7_10
                                                                · rcases e33 G with r3_9|b3_9
                                                                  · rcases e3 G with r0_5|b0_5
                                                                    · exact Or.inl (fast9 362515279905 0 1 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                                    · rcases e12 G with r1_4|b1_4
                                                                      · exact Or.inl (fast9 435805178145 0 1 4 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                                      · rcases e14 G with r1_6|b1_6
                                                                        · exact Or.inl (fast9 582292365345 0 1 6 4 5 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                        · exact Or.inr (fast10 76373168883745 0 1 6 11 10 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) (b4_0 G b0_4))
                                                                  · exact Or.inr (fast10 150920863831585 0 1 8 9 3 2 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 134430738153505 0 1 8 9 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 130305017358625 0 1 8 5 4 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 94845772920865 0 1 8 9 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                                    · exact Or.inr (fast10 134730275356705 0 1 5 4 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 132668690793505 0 1 5 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 132667348636705 0 1 5 2 3 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 35238803745 0 1 7 6 4 5 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 132375197135905 0 1 3 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 92784188622625 0 1 8 10 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 87980666991105 0 2 3 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 146742735142945 0 1 7 6 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 111631377498145 0 1 7 6 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 61870742044705 0 1 11 9 8 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 113903879266560 2 3 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 298777535265 0 1 2 9 8 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 97199414985505 0 1 2 3 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 132229168260385 0 1 8 9 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · rcases e23 G with r2_7|b2_7
                · rcases e27 G with r2_11|b2_11
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 363334152705 0 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e30 G with r3_6|b3_6
                        · rcases e24 G with r2_8|b2_8
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 443191494945 0 1 7 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 653745522465 0 1 7 5 4 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73669804492065 0 1 10 11 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150634003498785 0 1 7 5 4 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 131942274369825 0 1 7 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                      · rcases e25 G with r2_9|b2_9
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 52779083584545 0 1 11 2 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                          · rcases e52 G with r7_8|b7_8
                                            · rcases e44 G with r5_8|b5_8
                                              · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e21 G with r2_5|b2_5
                                                · rcases e53 G with r7_9|b7_9
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 75867225491745 0 1 7 11 10 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e12 G with r1_4|b1_4
                                                      · exact Or.inl (fast9 582240920865 0 1 4 5 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                      · rcases e3 G with r0_5|b0_5
                                                        · exact Or.inl (fast9 507688015905 0 1 7 6 3 8 9 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_0 G r0_5))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e56 G with r8_10|b8_10
                                                            · exact Or.inl (fast9 148460711991585 0 1 7 6 3 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                            · rcases e10 G with r1_2|b1_2
                                                              · rcases e34 G with r3_10|b3_10
                                                                · exact Or.inl (fast9 148732838437665 0 1 2 9 8 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                                · rcases e20 G with r2_4|b2_4
                                                                  · rcases e6 G with r0_8|b0_8
                                                                    · exact Or.inl (fast9 40893825825 0 1 2 3 6 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                                                                    · rcases e54 G with r7_10|b7_10
                                                                      · rcases e9 G with r0_11|b0_11
                                                                        · exact Or.inl (fast9 158331913519905 0 1 2 3 6 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                                                                        · rcases e49 G with r6_9|b6_9
                                                                          · exact Or.inl (fast9 436325597985 0 1 2 3 8 9 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                                                                          · rcases e35 G with r3_11|b3_11
                                                                            · exact Or.inl (fast9 132240164021025 0 1 2 9 8 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                                            · exact Or.inr (fast10 113911260270625 0 1 5 4 3 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                                      · rcases e4 G with r0_6|b0_6
                                                                        · exact Or.inl (fast9 23244325665 0 1 2 3 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                                        · exact Or.inr (fast10 132377775112225 0 1 4 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                                                  · exact Or.inr (fast10 130468230157345 0 1 4 2 3 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                              · exact Or.inr (fast10 169904617898785 0 1 2 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 130469387763745 0 1 4 7 6 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 148723285491745 0 1 8 9 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 169612562229025 0 1 8 9 4 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 76521120858145 0 1 5 11 10 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 169612562359585 0 1 8 9 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 158846736933120 2 3 6 4 5 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                                        · exact Or.inr (fast10 149159922652705 0 1 5 4 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 8386329728545 0 1 5 4 3 2 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 92801362204705 0 1 5 10 11 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_0 G b0_4))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e21 G with r2_5|b2_5
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 434605869345 0 1 7 3 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 93012617098785 0 1 7 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 167127751656225 0 1 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 130292221887265 0 1 2 3 6 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 94847776755745 0 1 8 9 11 10 7 6 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 5785431734305 0 1 8 9 10 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 186105367785505 0 1 8 9 5 4 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e35 G with r3_11|b3_11
                          · rcases e26 G with r2_10|b2_10
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 150647962149120 2 3 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                              · exact Or.inr (fast10 111566952988705 0 1 7 6 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 5060067550480 1 7 6 10 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 93020997771280 1 7 6 10 11 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 111532583852065 0 1 7 6 10 11 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_0 G b0_4))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 363302695425 0 2 3 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 130030219466785 0 1 8 9 6 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                · exact Or.inr (fast10 5787301353505 0 1 8 9 10 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))
        · exact Or.inr (fast10 97046524198945 0 1 8 9 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · rcases e28 G with r3_4|b3_4
        · rcases e53 G with r7_9|b7_9
          · rcases e29 G with r3_5|b3_5
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 207323826465 0 1 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e55 G with r7_11|b7_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73668628023585 0 1 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 290319716865 0 2 8 9 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 582292365345 0 1 6 4 5 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                        · exact Or.inr (fast10 132375247455265 0 1 6 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 9083983386145 0 1 8 9 3 2 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 97046524198945 0 1 8 9 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e6 G with r0_8|b0_8
              · rcases e15 G with r1_7|b1_7
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 590026650225 0 2 3 4 5 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 76072571537185 0 1 9 11 10 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 149096088228880 1 7 6 2 3 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 149095598540065 0 1 5 3 2 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · rcases e47 G with r5_11|b5_11
            · rcases e11 G with r1_3|b1_3
              · rcases e26 G with r2_10|b2_10
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 73669549658625 0 2 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · exact Or.inr (fast10 92773310048545 0 1 5 10 11 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 9085308765985 0 1 8 9 7 6 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 87980666991105 0 2 3 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 151076894417680 1 3 2 6 7 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_1 G b1_5))
            · exact Or.inr (fast10 148723285491745 0 1 8 9 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 94845880932385 0 1 8 9 11 10 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
    · exact Or.inr (fast10 94848037814305 0 1 8 9 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 132378025656385 0 4 5 1 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))

theorem b910_94 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (b0_4 : G.blue 0 4) (b3_8 : G.blue 3 8) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e10 G with r1_2|b1_2
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 111051875561985 0 2 3 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
      · rcases e5 G with r0_7|b0_7
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 298909631265 0 1 2 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e47 G with r5_11|b5_11
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 108852816644385 0 1 10 7 6 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 123371197366785 0 2 9 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 113252001645345 0 1 2 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 92361533621025 0 1 2 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 131943884993025 0 2 3 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                        · exact Or.inr (fast10 113610645870625 0 1 5 8 9 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 113613061881985 0 4 5 8 9 11 10 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e15 G with r1_7|b1_7
              · rcases e56 G with r8_10|b8_10
                · exact Or.inl (fast9 130041274958625 0 1 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e14 G with r1_6|b1_6
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 111631619066145 0 1 6 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 131943916450305 0 2 3 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 92361502163745 0 1 2 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 589333677345 0 1 7 3 2 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 414788650785 0 1 6 4 5 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 131943912256545 0 1 3 2 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 132304689169185 0 1 2 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 132375197135905 0 1 3 2 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 92786453512225 0 1 8 10 11 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 94845772924705 0 1 8 9 11 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 131943916450305 0 2 3 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 92978366849280 2 3 7 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e30 G with r3_6|b3_6
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 95075879105025 0 2 3 6 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 92361502163745 0 1 2 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150931173802785 0 1 2 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169905740603425 0 1 6 7 5 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 88404446052385 0 1 6 7 11 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 132375247470625 0 1 6 3 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 580954776865 0 1 6 7 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 94845772924705 0 1 8 9 11 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 132376321196065 0 1 6 7 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 132240264659745 0 1 2 9 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                · exact Or.inr (fast10 132376069537825 0 1 7 6 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · rcases e14 G with r1_6|b1_6
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 111051806345505 0 1 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e49 G with r6_9|b6_9
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 111631619066145 0 1 6 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e22 G with r2_6|b2_6
                  · rcases e56 G with r8_10|b8_10
                    · exact Or.inl (fast9 6895351925025 0 1 6 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 111640276120065 0 2 3 7 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 296409860385 0 1 6 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 550887643425 0 1 6 7 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 75867963754785 0 1 6 11 10 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 111051799034145 0 1 6 7 10 11 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167127747478305 0 1 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e11 G with r1_3|b1_3
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 52777976293665 0 1 11 6 7 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                              · rcases e48 G with r6_8|b6_8
                                                · rcases e7 G with r0_9|b0_9
                                                  · exact Or.inl (fast9 7251364430625 0 1 2 3 7 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 515552589345 0 1 3 4 5 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 94573476462625 0 1 8 3 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 92803912302625 0 1 5 10 11 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 113613168259105 0 1 3 8 9 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
                                        · exact Or.inr (fast10 88251386390305 0 1 8 9 11 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                                      · exact Or.inr (fast10 148478465708065 0 1 5 4 7 6 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 141400258934305 0 1 5 4 7 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 141400359596065 0 1 5 4 7 6 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e30 G with r3_6|b3_6
                            · rcases e48 G with r6_8|b6_8
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 92389956460800 2 3 7 10 11 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 94766104611105 0 1 9 6 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 167127751656225 0 1 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 130362323780385 0 1 2 3 7 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                                          · rcases e50 G with r6_10|b6_10
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e45 G with r5_9|b5_9
                                                · exact Or.inl (fast9 4987353964800 2 3 7 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                                                · rcases e27 G with r2_11|b2_11
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 4841327304960 2 3 7 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                                    · rcases e42 G with r5_6|b5_6
                                                      · rcases e41 G with r4_11|b4_11
                                                        · exact Or.inl (fast9 94559929665825 0 1 6 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                        · rcases e39 G with r4_9|b4_9
                                                          · exact Or.inl (fast9 4987352981760 2 3 7 10 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                                                          · rcases e12 G with r1_4|b1_4
                                                            · exact Or.inl (fast9 148435768641825 0 1 4 5 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 57176056334625 0 1 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                                              · rcases e53 G with r7_9|b7_9
                                                                · exact Or.inl (fast9 148796507949345 0 1 6 8 9 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                                · exact Or.inr (fast10 57830129692705 0 1 11 10 5 4 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 76101074747425 0 1 9 11 10 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 132667248236065 0 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 167843030390305 0 1 5 4 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 131970003914785 0 1 5 4 3 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 149095498143265 0 1 5 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 94845770831905 0 1 8 9 11 10 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 579894327585 0 1 3 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 550921189665 0 1 3 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 580978620705 0 1 3 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 3299700402465 0 1 10 7 6 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e52 G with r7_8|b7_8
                                                · exact Or.inl (fast9 148732083439905 0 1 6 9 8 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                · rcases e35 G with r3_11|b3_11
                                                  · exact Or.inl (fast9 75868030908705 0 1 3 11 10 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 106071351119905 0 1 5 4 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 129779570328865 0 1 5 3 2 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 123182500828705 0 1 5 4 3 2 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 129779572682785 0 1 3 4 5 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 73704479813665 0 1 10 11 5 4 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 92804196892705 0 1 5 10 11 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 92804045900065 0 1 5 10 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 92387585062945 0 1 5 10 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e35 G with r3_11|b3_11
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 111276311212560 1 2 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_1 G r1_6))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 129743764883745 0 1 6 4 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 76375662395425 0 1 5 11 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                · exact Or.inr (fast10 92941635837985 0 1 5 10 11 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 92804196991105 0 4 5 10 11 9 8 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 132375197139745 0 1 2 3 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 132366607205665 0 1 8 3 2 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))

theorem b910_95 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (b0_4 : G.blue 0 4) (b3_8 : G.blue 3 8) (r2_4 : G.red 2 4) (r6_11 : G.red 6 11) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e25 G with r2_9|b2_9
    · rcases e4 G with r0_6|b0_6
      · rcases e10 G with r1_2|b1_2
        · rcases e56 G with r8_10|b8_10
          · exact Or.inl (fast9 113902619992320 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 73667370715425 0 1 10 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 208463557665 0 1 9 2 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e37 G with r4_7|b4_7
                · rcases e27 G with r2_11|b2_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150633216099105 0 1 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 167632660865280 2 3 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 148434226397985 0 1 2 3 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 140739524051745 0 1 2 3 5 4 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e14 G with r1_6|b1_6
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 148434226275105 0 1 2 4 5 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 652958122785 0 1 2 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 40673624865 0 1 2 3 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 52778863383585 0 1 11 2 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e21 G with r2_5|b2_5
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 167125890515745 0 1 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e26 G with r2_10|b2_10
                                                  · rcases e49 G with r6_9|b6_9
                                                    · rcases e57 G with r8_11|b8_11
                                                      · exact Or.inl (fast9 151075561939200 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                                      · rcases e24 G with r2_8|b2_8
                                                        · rcases e33 G with r3_9|b3_9
                                                          · exact Or.inl (fast9 515552600865 0 1 2 4 5 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                          · rcases e43 G with r5_7|b5_7
                                                            · rcases e12 G with r1_4|b1_4
                                                              · exact Or.inl (fast9 579975992865 0 1 4 5 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                              · rcases e5 G with r0_7|b0_7
                                                                · exact Or.inl (fast9 363302683425 0 1 2 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                                · rcases e23 G with r2_7|b2_7
                                                                  · rcases e30 G with r3_6|b3_6
                                                                    · rcases e41 G with r4_11|b4_11
                                                                      · exact Or.inl (fast9 131941551981345 0 1 2 3 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                                      · rcases e38 G with r4_8|b4_8
                                                                        · exact Or.inl (fast9 579977233185 0 1 2 3 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                                        · exact Or.inr (fast10 167562246909985 0 1 5 4 8 9 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                                    · exact Or.inr (fast10 6225140088865 0 1 4 5 10 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                                  · exact Or.inr (fast10 6225022650145 0 1 4 5 10 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 130032292483105 0 1 8 9 3 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 182072257046305 0 1 5 4 10 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 181928778268705 0 1 5 4 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 182072257050145 0 1 5 4 10 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                              · exact Or.inr (fast10 151139902968865 0 1 5 2 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 146898454577185 0 1 5 4 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 111065582682145 0 1 8 3 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 97200539041825 0 1 6 7 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 8810967745825 0 1 8 3 2 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 140739524051745 0 1 2 3 5 4 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                        · exact Or.inr (fast10 132166438223905 0 1 9 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132164743747105 0 1 9 8 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · rcases e22 G with r2_6|b2_6
                  · rcases e48 G with r6_8|b6_8
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 296462291745 0 1 2 9 8 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · exact Or.inr (fast10 130332128223265 0 1 5 4 7 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                    · exact Or.inr (fast10 92803912302625 0 1 5 10 11 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                  · exact Or.inr (fast10 8810967745825 0 1 8 3 2 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 132375197139745 0 1 2 3 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132377773998145 0 4 5 1 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 132366607205665 0 1 8 3 2 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
  · rcases e4 G with r0_6|b0_6
    · rcases e15 G with r1_7|b1_7
      · rcases e25 G with r2_9|b2_9
        · rcases e26 G with r2_10|b2_10
          · rcases e42 G with r5_6|b5_6
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 140738452407585 0 1 7 3 2 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e49 G with r6_9|b6_9
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 589333677345 0 1 7 3 2 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 141180826305825 0 1 7 3 2 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 7177846670625 0 1 7 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 443346339105 0 1 7 3 2 9 8 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_0 G r0_6))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 580777297185 0 1 7 3 2 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 361742403105 0 1 7 8 9 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 111050834261025 0 1 3 2 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                                    · rcases e5 G with r0_7|b0_7
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 129744922555425 0 1 3 2 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 619639683105 0 1 3 7 6 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e48 G with r6_8|b6_8
                                              · rcases e45 G with r5_9|b5_9
                                                · exact Or.inl (fast9 444937274145 0 1 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                · rcases e27 G with r2_11|b2_11
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 76311234085665 0 1 2 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e24 G with r2_8|b2_8
                                                      · rcases e50 G with r6_10|b6_10
                                                        · rcases e3 G with r0_5|b0_5
                                                          · exact Or.inl (fast9 433919112225 0 1 3 2 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                          · rcases e43 G with r5_7|b5_7
                                                            · exact Or.inl (fast9 363302683425 0 1 2 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                            · rcases e21 G with r2_5|b2_5
                                                              · rcases e9 G with r0_11|b0_11
                                                                · exact Or.inl (fast9 167125891494945 0 1 3 2 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                                · rcases e23 G with r2_7|b2_7
                                                                  · rcases e8 G with r0_10|b0_10
                                                                    · exact Or.inl (fast9 150633217078305 0 1 3 2 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                                    · rcases e30 G with r3_6|b3_6
                                                                      · rcases e39 G with r4_9|b4_9
                                                                        · exact Or.inl (fast9 444936291105 0 1 2 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                                        · rcases e37 G with r4_7|b4_7
                                                                          · exact Or.inl (fast9 363301700385 0 1 2 8 9 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                                                          · rcases e53 G with r7_9|b7_9
                                                                            · exact Or.inl (fast9 582342673185 0 1 2 4 5 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                            · rcases e35 G with r3_11|b3_11
                                                                              · exact Or.inl (fast9 70371302061345 0 1 3 11 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                                              · exact Or.inr (fast10 169768517926945 0 1 5 4 7 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                                      · exact Or.inr (fast10 186398983340065 0 1 5 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 186398899455265 0 1 5 3 2 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 167632577385505 0 1 5 2 3 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 167836168486945 0 1 5 4 8 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 167632577381665 0 1 5 3 2 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 113975550821665 0 1 5 3 2 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 167836420145185 0 1 5 4 8 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 167843032613665 0 1 2 3 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                      · rcases e30 G with r3_6|b3_6
                                        · rcases e23 G with r2_7|b2_7
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 433950569505 0 1 3 2 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                              · rcases e10 G with r1_2|b1_2
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 433919112225 0 1 3 2 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                  · rcases e50 G with r6_10|b6_10
                                                    · rcases e9 G with r0_11|b0_11
                                                      · exact Or.inl (fast9 167125891494945 0 1 3 2 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e27 G with r2_11|b2_11
                                                        · rcases e8 G with r0_10|b0_10
                                                          · exact Or.inl (fast9 150633217078305 0 1 3 2 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                          · rcases e48 G with r6_8|b6_8
                                                            · rcases e7 G with r0_9|b0_9
                                                              · exact Or.inl (fast9 652959101985 0 1 3 2 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                              · rcases e58 G with r9_10|b9_10
                                                                · exact Or.inl (fast9 148868012454945 0 1 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                                · rcases e21 G with r2_5|b2_5
                                                                  · rcases e40 G with r4_10|b4_10
                                                                    · exact Or.inl (fast9 148434226394145 0 1 3 2 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                                    · rcases e39 G with r4_9|b4_9
                                                                      · exact Or.inl (fast9 515552719905 0 1 3 2 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                                      · rcases e35 G with r3_11|b3_11
                                                                        · exact Or.inl (fast9 75866462172705 0 1 3 11 10 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                                                                        · exact Or.inr (fast10 151005147983905 0 1 5 4 9 8 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                                                  · exact Or.inr (fast10 167632577385505 0 1 5 2 3 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                            · exact Or.inr (fast10 99400981676065 0 1 5 4 11 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                                                        · exact Or.inr (fast10 150657255630625 0 1 5 4 8 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 132378025541665 0 1 5 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 150665847784225 0 1 2 3 5 4 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 151142586664225 0 1 5 3 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 149097108489505 0 1 5 3 2 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 149097192374305 0 1 5 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e48 G with r6_8|b6_8
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 516356900385 0 1 7 5 4 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 113612632502305 0 1 3 8 9 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 148452954222625 0 1 3 8 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 141245646779425 0 1 3 2 7 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 141245713887265 0 1 3 6 7 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 146742986801185 0 1 6 7 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 167170699969825 0 1 5 3 2 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                · exact Or.inr (fast10 148723537149985 0 1 8 9 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 94847786156065 0 1 8 9 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 94845772924705 0 1 8 9 11 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 132366607205665 0 1 8 3 2 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 92802173796385 0 1 7 10 11 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 132377773883425 0 1 5 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_96 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (b0_4 : G.blue 0 4) (b3_8 : G.blue 3 8) (r2_4 : G.red 2 4) (b6_11 : G.blue 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · rcases e53 G with r7_9|b7_9
    · rcases e10 G with r1_2|b1_2
      · rcases e54 G with r7_10|b7_10
        · rcases e21 G with r2_5|b2_5
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 590394753825 0 1 2 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57176056334625 0 1 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e30 G with r3_6|b3_6
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167127751656225 0 1 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 131943884993040 1 2 3 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 151076886216960 2 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 582310244880 1 2 3 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 92359899908385 0 1 7 10 11 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 9303771908385 0 1 7 6 4 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 5499296170785 0 1 2 3 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 8131245541665 0 1 7 6 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 4399498213665 0 1 3 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                          · rcases e22 G with r2_6|b2_6
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 7113338280225 0 1 7 6 3 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 131962980938785 0 1 3 2 8 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 185843327644705 0 1 3 2 6 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 362515268385 0 1 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e35 G with r3_11|b3_11
                                              · exact Or.inl (fast9 95074201389345 0 1 7 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 8286658371840 2 3 6 4 5 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                                · exact Or.inr (fast10 111065834340385 0 1 8 3 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 61869014021665 0 1 11 9 8 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 131954391008545 0 1 8 3 2 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 186251260233505 0 1 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 361723529505 0 1 7 8 9 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 75868040332065 0 1 2 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e37 G with r4_7|b4_7
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 654798373665 0 1 2 3 6 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e28 G with r3_4|b3_4
                                                · rcases e56 G with r8_10|b8_10
                                                  · exact Or.inl (fast9 167569558544640 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                                  · rcases e17 G with r1_9|b1_9
                                                    · exact Or.inl (fast9 207324932385 0 1 9 7 6 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                                    · rcases e25 G with r2_9|b2_9
                                                      · rcases e5 G with r0_7|b0_7
                                                        · rcases e43 G with r5_7|b5_7
                                                          · rcases e8 G with r0_10|b0_10
                                                            · exact Or.inl (fast9 9897843770145 0 1 2 3 6 4 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_0 G r0_10))
                                                            · rcases e18 G with r1_10|b1_10
                                                              · exact Or.inl (fast9 3301060334625 0 1 10 2 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                              · rcases e35 G with r3_11|b3_11
                                                                · exact Or.inl (fast9 131943815799585 0 1 2 5 4 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                                · rcases e24 G with r2_8|b2_8
                                                                  · rcases e55 G with r7_11|b7_11
                                                                    · rcases e33 G with r3_9|b3_9
                                                                      · exact Or.inl (fast9 517816541985 0 1 2 5 4 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                                      · rcases e14 G with r1_6|b1_6
                                                                        · exact Or.inl (fast9 582287119905 0 1 6 4 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                        · rcases e50 G with r6_10|b6_10
                                                                          · exact Or.inl (fast9 148436586677025 0 1 2 3 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                                          · exact Or.inr (fast10 92938857766945 0 1 6 10 11 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                                    · rcases e14 G with r1_6|b1_6
                                                                      · exact Or.inl (fast9 582287119905 0 1 6 4 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                      · exact Or.inr (fast10 88541884997665 0 1 6 7 11 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                                  · exact Or.inr (fast10 99608884963105 0 1 5 4 11 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 111340712230945 0 1 8 9 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 146525651402785 0 1 8 9 10 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 95275262970145 0 1 5 4 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                                                · rcases e25 G with r2_9|b2_9
                                                  · rcases e24 G with r2_8|b2_8
                                                    · rcases e5 G with r0_7|b0_7
                                                      · rcases e43 G with r5_7|b5_7
                                                        · rcases e17 G with r1_9|b1_9
                                                          · exact Or.inl (fast9 208683881505 0 1 9 2 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                          · rcases e14 G with r1_6|b1_6
                                                            · exact Or.inl (fast9 582292342305 0 1 6 4 5 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                            · exact Or.inr (fast10 76592208904225 0 1 6 11 10 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 111340712230945 0 1 8 9 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                      · exact Or.inr (fast10 141247133274145 0 1 5 4 3 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 186397289109025 0 1 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 167649756861985 0 1 5 4 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 132604266545185 0 1 5 4 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 62080876675105 0 1 11 6 7 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 62079467410465 0 1 11 2 3 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 131954391008545 0 1 8 3 2 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 61869014017825 0 1 11 9 8 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e39 G with r4_9|b4_9
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 113801925239040 2 3 6 4 5 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_2 G r2_7))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 9416552547105 0 1 2 5 4 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                            · exact Or.inr (fast10 93086809194625 0 4 5 10 11 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 95220305231905 0 1 7 6 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 132604266414145 0 4 5 1 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                · rcases e33 G with r3_9|b3_9
                  · rcases e5 G with r0_7|b0_7
                    · rcases e24 G with r2_8|b2_8
                      · rcases e43 G with r5_7|b5_7
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 208715334945 0 1 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 132164844408865 0 1 9 8 3 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 53075185917985 0 1 11 9 8 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 131954391012385 0 1 8 2 3 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 92804196892705 0 1 5 10 11 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 132229268918305 0 1 8 9 3 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · rcases e14 G with r1_6|b1_6
            · rcases e34 G with r3_10|b3_10
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 113249753532705 0 1 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e5 G with r0_7|b0_7
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 111632910926625 0 1 2 3 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 111053225018145 0 1 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 9305320588065 0 1 2 4 5 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 8286686675745 0 1 2 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167127462212385 0 1 2 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 346154287905 0 1 2 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 6943217763105 0 1 2 3 9 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 151139902968865 0 1 5 2 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                              · exact Or.inr (fast10 167413538248225 0 1 8 9 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · exact Or.inr (fast10 167632577385505 0 1 5 2 3 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                  · exact Or.inr (fast10 141247133013025 0 1 5 2 3 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 94845772920865 0 1 8 9 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 70738171820065 0 1 6 11 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 97046775857185 0 1 8 9 11 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132375197139745 0 1 2 3 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
  · rcases e28 G with r3_4|b3_4
    · rcases e17 G with r1_9|b1_9
      · rcases e47 G with r5_11|b5_11
        · rcases e14 G with r1_6|b1_6
          · rcases e5 G with r0_7|b0_7
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 92359033850145 0 1 6 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 8810716087585 0 1 8 3 2 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 92804045900065 0 1 5 10 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
          · exact Or.inr (fast10 74039232067600 1 5 10 11 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 140752111420705 0 1 8 3 2 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 74394825164560 1 5 10 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
    · exact Or.inr (fast10 92360960284705 0 1 5 10 11 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))

theorem b910_97 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 113902538207745 0 2 3 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e14 G with r1_6|b1_6
    · exact Or.inl (fast9 113902588526625 0 1 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 113903125397505 0 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
      · rcases e26 G with r2_10|b2_10
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 131942274369825 0 1 7 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 74320237167105 0 2 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e25 G with r2_9|b2_9
              · rcases e59 G with r9_11|b9_11
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 97199409269025 0 1 4 5 11 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 115964709699840 2 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 115964172837120 2 3 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 111274171564545 0 2 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 74288024912385 0 2 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 590460769825 0 1 5 4 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                        · exact Or.inr (fast10 372173408545 0 1 4 5 9 8 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_7 (b7_0 G b0_7))
                · rcases e18 G with r1_10|b1_10
                  · rcases e34 G with r3_10|b3_10
                    · rcases e27 G with r2_11|b2_11
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 53431377396225 0 2 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 74288024911905 0 1 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 74285877430305 0 1 10 11 5 4 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 655640253985 0 1 5 4 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111568909238305 0 1 5 4 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 106071350002960 1 5 4 3 2 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 111568908140560 1 5 4 3 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 169906056413200 1 5 4 3 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 518234854945 0 1 5 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
        · rcases e49 G with r6_9|b6_9
          · rcases e9 G with r0_11|b0_11
            · rcases e57 G with r8_11|b8_11
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 123799016374305 0 1 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 123799016374785 0 2 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 123798211080705 0 2 3 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e51 G with r6_11|b6_11
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 161989096046625 0 1 10 8 9 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 130382460813345 0 1 4 5 8 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 167294969053185 0 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 53431377396225 0 2 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150784582221825 0 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169326774802465 0 1 4 5 3 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e59 G with r9_11|b9_11
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 71021670838785 0 2 3 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 167568236347905 0 2 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 129745211852065 0 1 4 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 130333467165985 0 1 4 3 2 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                        · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e17 G with r1_9|b1_9
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 132186282197025 0 1 9 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 164052836155425 0 1 9 8 10 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 75910067287585 0 1 7 11 10 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 7740665124385 0 1 6 7 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 162879496454145 0 9 8 10 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 10121632970785 0 1 9 8 5 4 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 113613162453025 0 1 5 8 9 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
              · rcases e52 G with r7_8|b7_8
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 167294969053185 0 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 113548737943585 0 1 5 9 8 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 148475412239905 0 1 5 4 3 2 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_0 G b0_7))
            · exact Or.inr (fast10 185818057963585 0 7 6 1 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e19 G with r1_11|b1_11
              · rcases e38 G with r4_8|b4_8
                · rcases e58 G with r9_10|b9_10
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 57198344800545 0 1 11 10 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 52793861114145 0 1 11 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 9445512118305 0 1 7 6 4 5 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 57196220451105 0 1 11 10 8 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 53431377395745 0 1 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 591215744545 0 1 5 4 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 299094214945 0 1 6 9 8 5 4 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 8249175987745 0 1 5 4 3 2 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · rcases e21 G with r2_5|b2_5
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 113902619984385 0 2 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 582659494945 0 1 5 2 3 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · rcases e44 G with r5_8|b5_8
                · rcases e39 G with r4_9|b4_9
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 111686337442305 0 2 3 8 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 57757260604705 0 1 11 10 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 57727196292385 0 1 11 10 2 3 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 186106924529680 1 5 8 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 113548785129505 0 1 6 9 8 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))

theorem b910_98 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · exact Or.inl (fast9 113903942173185 0 2 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e4 G with r0_6|b0_6
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 130041023312385 0 2 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
      · rcases e50 G with r6_10|b6_10
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 8349521621505 0 2 3 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e6 G with r0_8|b0_8
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 131981744812545 0 2 3 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 131981747945985 0 2 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 74295795974145 0 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 78719603454465 0 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 92399359505025 0 2 3 10 11 7 6 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_8 (r8_0 G r0_8))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 131981716488225 0 1 6 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 131981744550945 0 1 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 111340450482465 0 1 8 9 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 94597786632225 0 1 6 7 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 94589198794785 0 1 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 76520043773985 0 1 7 11 10 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e52 G with r7_8|b7_8
                                                · rcases e30 G with r3_6|b3_6
                                                  · exact Or.inl (fast9 94572076108065 0 1 8 7 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e32 G with r3_8|b3_8
                                                    · exact Or.inl (fast9 94589188868385 0 1 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 167633456484385 0 1 7 6 3 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 6958663432225 0 1 7 8 9 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 6941550671905 0 1 7 6 9 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 92373599649825 0 1 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 167632584389665 0 1 3 2 4 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 148868743962880 2 3 7 6 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 132574450286625 0 1 8 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 74321556931185 0 2 10 11 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 169695005589760 2 6 7 3 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 129783230103585 0 1 6 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 94589198794785 0 1 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 94589188868385 0 1 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 76311270949120 2 4 5 11 10 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6))
                                      · exact Or.inr (fast10 130105741615360 2 3 4 8 9 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_2 G b2_6))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 94572086034465 0 1 8 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 57176343795745 0 1 11 10 3 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 95075984154880 2 3 4 5 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 131981716488225 0 1 6 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 94597778802465 0 1 6 7 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 9302955002145 0 1 6 4 5 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 113903941988865 0 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 97200528951585 0 1 6 7 11 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · rcases e54 G with r7_10|b7_10
                                              · rcases e34 G with r3_10|b3_10
                                                · rcases e49 G with r6_9|b6_9
                                                  · exact Or.inl (fast9 92949115318785 0 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 289468413985 0 1 8 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 94845773903905 0 1 8 9 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 167415520448545 0 1 8 9 3 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 290603829025 0 1 8 9 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 169612562355745 0 1 8 9 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 113537471567905 0 1 8 9 3 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 111338448320545 0 1 8 9 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e52 G with r7_8|b7_8
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 129756414642465 0 1 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 94572086034465 0 1 8 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 131955974998305 0 1 8 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 653970069025 0 1 6 7 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                              · exact Or.inr (fast10 113250832832545 0 1 6 7 3 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e2 G with r0_4|b0_4
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 95211959222385 0 4 6 7 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 169686415206160 1 6 7 8 9 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 434925893665 0 1 6 7 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 57692586534160 1 5 11 10 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e26 G with r2_10|b2_10
                          · rcases e2 G with r0_4|b0_4
                            · rcases e59 G with r9_11|b9_11
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 130105447821825 0 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 3952535273985 0 2 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e35 G with r3_11|b3_11
                                      · exact Or.inl (fast9 78719603454465 0 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 109214442258465 0 1 10 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 74038660104705 0 2 10 11 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 169342818276880 1 6 7 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 93021246883600 1 6 7 10 11 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 141399759930640 1 6 7 3 2 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 78719603454465 0 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 3953354146305 0 2 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 130030140819745 0 1 8 9 5 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                              · exact Or.inr (fast10 434925893665 0 1 6 7 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 130404644308240 1 6 7 3 2 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 132603665466640 1 6 7 3 2 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
            · rcases e18 G with r1_10|b1_10
              · rcases e49 G with r6_9|b6_9
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 3659421649185 0 1 10 8 9 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 3659413293345 0 1 10 8 9 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 78719603454465 0 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 3951454090785 0 1 10 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 76374047983905 0 1 7 11 10 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 109214441670945 0 1 10 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · exact Or.inr (fast10 141399726376225 0 1 7 3 2 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 76527730853665 0 1 5 11 10 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 663408117025 0 1 5 4 2 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 663441663265 0 1 5 4 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 74328709695265 0 1 10 11 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e16 G with r1_8|b1_8
          · rcases e52 G with r7_8|b7_8
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 14050298145 0 1 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e9 G with r0_11|b0_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167139817685025 0 1 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 158619707768865 0 1 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 158344824640545 0 1 8 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 158344829862945 0 1 8 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 129757555479585 0 1 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 105568015045665 0 1 8 2 3 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 111276026560545 0 1 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 92373599649825 0 1 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 57610410197025 0 1 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 6804396931105 0 1 9 7 6 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 57176310249505 0 1 11 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 75868285864225 0 1 5 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 76529710301440 2 4 5 11 10 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 148658860990720 2 3 9 8 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 167415268790305 0 1 8 9 3 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
    · rcases e18 G with r1_10|b1_10
      · rcases e40 G with r4_10|b4_10
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 113903941988865 0 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 127098366984225 0 1 10 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e25 G with r2_9|b2_9
              · rcases e17 G with r1_9|b1_9
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 5720904206625 0 1 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 126445531990305 0 1 10 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 74218478176545 0 1 10 11 7 6 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 123517256630305 0 1 5 4 9 8 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 7920004008225 0 1 9 8 6 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 590460773665 0 1 5 4 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                      · exact Or.inr (fast10 111633081843745 0 1 5 3 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 88184443082785 0 1 9 8 11 5 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 70805122746145 0 1 5 11 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 75868889581345 0 1 5 11 10 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 73669868422945 0 1 10 11 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_99 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (_b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (r1_7 : G.red 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · exact Or.inl (fast9 113903405432865 0 1 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 8350295457825 0 1 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
    · rcases e51 G with r6_11|b6_11
      · exact Or.inl (fast9 95138692991265 0 1 7 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e24 G with r2_8|b2_8
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 649419098145 0 1 7 6 4 5 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8) r2_9 (r9_0 G r0_9))
          · rcases e33 G with r3_9|b3_9
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 6142675683105 0 1 7 6 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e20 G with r2_4|b2_4
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 580693366305 0 1 7 6 4 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 8350289167905 0 1 7 6 4 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 96758754748705 0 1 5 4 11 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · rcases e9 G with r0_11|b0_11
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 167500301993505 0 1 7 6 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 167496015028480 2 3 7 6 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
                  · exact Or.inr (fast10 185819481793825 0 1 5 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e8 G with r0_10|b0_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 10411873469985 0 1 7 6 4 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e49 G with r6_9|b6_9
                  · rcases e18 G with r1_10|b1_10
                    · rcases e4 G with r0_6|b0_6
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 619354355745 0 1 7 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 150977562834465 0 1 7 6 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 653707798305 0 1 7 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 653714065185 0 1 7 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167500301993505 0 1 7 6 9 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 7177763096865 0 1 7 6 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 186178246043425 0 1 5 8 9 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 132166186574080 2 3 9 8 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                      · exact Or.inr (fast10 92361563997985 0 1 5 10 11 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e52 G with r7_8|b7_8
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 229371282465 0 1 9 2 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 169477266568720 1 9 8 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 169769322107920 1 5 4 2 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 74255700424225 0 1 10 11 4 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                  · exact Or.inr (fast10 167496015028480 2 3 7 6 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
              · exact Or.inr (fast10 169687584366625 0 1 5 8 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e39 G with r4_9|b4_9
          · rcases e6 G with r0_8|b0_8
            · rcases e1 G with r0_3|b0_3
              · rcases e17 G with r1_9|b1_9
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 619354355745 0 1 7 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 589289555745 0 1 7 6 4 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 6005236733985 0 1 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 132393239642145 0 1 7 6 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · exact Or.inr (fast10 146897350631680 2 3 7 6 10 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                    · exact Or.inr (fast10 97419328364800 2 3 7 6 11 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 71096290474000 1 5 4 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
              · rcases e49 G with r6_9|b6_9
                · rcases e52 G with r7_8|b7_8
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 619354355745 0 1 7 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 130086841911585 0 1 7 6 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 589283288865 0 1 7 6 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 132393239642145 0 1 7 6 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 8109771032865 0 1 7 6 4 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 148847259355425 0 1 7 6 4 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 453240882465 0 1 4 5 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 9317231296545 0 1 4 5 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 106069673158945 0 1 5 7 6 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 111566074915105 0 1 4 5 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 146898455568640 2 3 4 5 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 71096290474000 1 5 4 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 95073399515425 0 1 5 4 11 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 87997273123105 0 1 5 4 11 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 88476430412065 0 1 5 4 11 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 88005863049505 0 1 5 4 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 95220305240320 2 3 7 6 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8))

theorem b910_100 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (r2_4 : G.red 2 4) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 57794523236385 0 1 11 10 7 6 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 8351114338560 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 7178299836705 0 1 4 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e6 G with r0_8|b0_8
        · rcases e58 G with r9_10|b9_10
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 8836727780385 0 1 3 2 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e14 G with r1_6|b1_6
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 131980100658465 0 1 6 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 113902583285025 0 1 6 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 6142927337505 0 1 6 7 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 6005488879905 0 1 6 7 10 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 7176946190625 0 1 6 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 5911009036065 0 1 6 7 10 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 150929456457505 0 1 4 9 8 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 130332192080385 0 2 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e32 G with r3_8|b3_8
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10048193840385 0 9 8 3 2 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 9429437456640 2 3 8 5 4 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_2 G r2_9))
                      · exact Or.inr (fast10 169905741647905 0 1 6 7 3 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 8351114330625 0 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 141246881485840 1 4 5 2 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
          · rcases e4 G with r0_6|b0_6
            · rcases e24 G with r2_8|b2_8
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 113902566462465 0 6 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e38 G with r4_8|b4_8
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167351085761025 0 2 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 113612773405185 0 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 8351114330625 0 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e49 G with r6_9|b6_9
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 3338347644705 0 1 10 7 6 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 113264881370145 0 1 8 2 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 7711771395105 0 1 8 2 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 95191373448225 0 1 8 2 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e52 G with r7_8|b7_8
                                            · rcases e11 G with r1_3|b1_3
                                              · exact Or.inl (fast9 648680911905 0 1 3 2 4 5 8 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_6 G r6_8) r6_9 (r9_0 G r0_9))
                                              · rcases e34 G with r3_10|b3_10
                                                · exact Or.inl (fast9 7230443246625 0 1 8 2 3 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 633625527585 0 1 8 3 2 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                  · exact Or.inr (fast10 186369104373025 0 1 4 5 2 3 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 176576578938145 0 1 4 5 2 3 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186398097294625 0 1 7 3 2 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 132604434207760 1 4 5 2 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 176542353417505 0 1 4 5 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 176576427937825 0 1 4 5 3 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 8351115313665 0 2 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 186398698135585 0 1 5 6 7 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 8351111185185 0 1 2 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 167635262452240 1 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
              · exact Or.inr (fast10 167635261211920 1 4 5 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
            · rcases e44 G with r5_8|b5_8
              · rcases e32 G with r3_8|b3_8
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 3952535273985 0 2 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 148436657853985 0 1 4 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148870448300065 0 1 5 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148870449528865 0 1 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · rcases e59 G with r9_11|b9_11
          · rcases e33 G with r3_9|b3_9
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 8351114330625 0 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e48 G with r6_8|b6_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3918168229665 0 1 10 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 76108549136640 2 3 9 11 10 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_2 G r2_4))
                    · exact Or.inr (fast10 73711579916065 0 1 10 11 7 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_0 G b0_8))
                · rcases e58 G with r9_10|b9_10
                  · rcases e34 G with r3_10|b3_10
                    · rcases e27 G with r2_11|b2_11
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 8349467043105 0 1 6 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 5017973502465 0 2 3 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3918168229665 0 1 10 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 73712532485665 0 1 10 11 5 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 123190554875425 0 1 4 5 3 2 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 129787624640545 0 1 4 5 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 132604435320865 0 1 4 5 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · rcases e46 G with r5_10|b5_10
              · rcases e22 G with r2_6|b2_6
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 8349473375265 0 1 6 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 8351114330625 0 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 88623485585185 0 1 6 7 11 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 71031615162145 0 1 5 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 111713982840865 0 1 4 5 10 11 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 8351114330625 0 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 141400796783905 0 1 4 5 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))

theorem b910_101 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b1_7 : G.blue 1 7) (r2_4 : G.red 2 4) (b7_10 : G.blue 7 10) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · exact Or.inl (fast9 113902619992320 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
  · rcases e6 G with r0_8|b0_8
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 131981497270785 0 2 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 131980151043105 0 1 3 2 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
        · rcases e39 G with r4_9|b4_9
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 74255773861665 0 1 10 11 6 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e2 G with r0_4|b0_4
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 92947488387585 0 2 3 10 11 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 95138693579265 0 2 7 6 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 111274130671905 0 1 9 8 10 11 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e4 G with r0_6|b0_6
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 71021670838785 0 2 3 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 148459996066305 0 2 3 4 5 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 53356452448545 0 1 11 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150656300286465 0 2 4 5 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 637106860545 0 2 3 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 169533101139745 0 1 9 5 4 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169550016435745 0 1 9 8 3 2 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169476197147920 1 9 8 7 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 111777605493520 1 3 2 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 130103284150785 0 2 3 8 9 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                            · exact Or.inr (fast10 92567725176865 0 1 9 10 11 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 132167323635745 0 1 9 8 3 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 113902616847105 0 3 2 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 113475188730145 0 1 9 8 5 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
              · rcases e32 G with r3_8|b3_8
                · rcases e22 G with r2_6|b2_6
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53429460629025 0 1 11 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 76510597773345 0 1 6 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 113902616773665 0 1 4 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 111067981689345 0 2 3 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 130105699480065 0 2 3 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 92990446444800 2 3 8 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 132578493346305 0 2 3 8 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 113902619984385 0 2 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e33 G with r3_9|b3_9
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 150993988104705 0 2 3 8 9 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169769325048865 0 1 3 2 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 148732043210785 0 1 3 9 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 6078999442465 0 1 3 2 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 151069576410145 0 1 3 2 8 9 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111051808605985 0 1 6 7 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 111091598426625 0 2 4 5 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 641678721825 0 1 2 3 8 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 148666154492160 2 3 9 4 5 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 130088127054625 0 1 2 3 9 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 7113818129185 0 1 2 3 7 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 8132530680865 0 1 3 2 8 9 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 148868945293345 0 1 3 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 148435774354465 0 1 3 2 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 111274130671905 0 1 9 8 10 11 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                  · exact Or.inr (fast10 148659028774945 0 1 9 8 3 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
          · rcases e32 G with r3_8|b3_8
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150783534712065 0 9 8 3 2 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e52 G with r7_8|b7_8
                · rcases e16 G with r1_8|b1_8
                  · rcases e49 G with r6_9|b6_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73706018080545 0 1 10 11 6 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 425329181985 0 1 8 3 2 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 632518248225 0 1 8 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 92992316639265 0 1 8 10 11 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 169670538979105 0 1 5 4 9 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 11440052580385 0 1 3 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11431332754465 0 1 3 2 8 9 4 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169739376996385 0 1 3 5 4 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169614707617825 0 1 8 9 4 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169769324326945 0 1 3 5 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 113902616838945 0 1 2 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 150996562358800 1 2 3 8 9 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
    · rcases e33 G with r3_9|b3_9
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 95137887881505 0 1 4 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e58 G with r9_10|b9_10
          · rcases e24 G with r2_8|b2_8
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 111325679727105 0 2 3 9 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 76510597777185 0 1 6 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 132186313662720 2 3 9 5 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 113902616838945 0 1 2 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 130405147624225 0 1 2 3 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 94602833135905 0 1 4 5 11 10 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 132604435320865 0 1 4 5 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 95137887881505 0 1 4 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · exact Or.inr (fast10 95221308424225 0 1 4 5 11 10 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_102 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r8_10 : G.red 8 10) (r0_9 : G.red 0 9) (b5_11 : G.blue 5 11) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (_b1_7 : G.blue 1 7) (r2_4 : G.red 2 4) (b7_10 : G.blue 7 10) (b6_11 : G.blue 6 11) (r3_9 : G.red 3 9) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 57793085605665 0 1 11 10 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
  · rcases e14 G with r1_6|b1_6
    · exact Or.inl (fast9 7176946190625 0 1 6 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 5723453325825 0 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e28 G with r3_4|b3_4
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 8349423055905 0 1 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e24 G with r2_8|b2_8
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167413537985025 0 2 8 9 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e22 G with r2_6|b2_6
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3951374460705 0 1 10 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 130395212624385 0 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 6006667157760 2 3 4 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 6141807658785 0 1 4 5 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 6893581382145 0 2 3 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 8350295458305 0 2 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 8349490160385 0 3 2 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 88469888280865 0 1 4 5 11 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 106135525798945 0 1 3 2 5 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 6893581382145 0 2 3 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 8350547116545 0 2 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e45 G with r5_9|b5_9
                                      · rcases e8 G with r0_10|b0_10
                                        · rcases e35 G with r3_11|b3_11
                                          · exact Or.inl (fast9 76519144108545 0 2 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 10192098374145 0 2 3 9 8 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 150634606389025 0 1 5 4 7 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 169325635074145 0 6 7 4 5 1 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 88470429709345 0 1 3 2 11 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 88543340803105 0 1 3 2 11 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 88616456369185 0 1 3 2 11 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e48 G with r6_8|b6_8
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 57827562750465 0 2 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 123517357299745 0 1 5 4 9 8 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 176429834186785 0 1 3 7 6 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 158847760479265 0 1 3 2 5 4 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_0 G b0_7))
                · rcases e59 G with r9_11|b9_11
                  · rcases e2 G with r0_4|b0_4
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 113610483905025 0 2 3 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 7928518624545 0 1 9 3 2 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 186043068339745 0 1 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 148435774354465 0 1 3 2 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 6141807658785 0 1 4 5 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e52 G with r7_8|b7_8
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 9428618584320 2 3 8 7 6 4 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_2 G r2_9))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 632518248225 0 1 8 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 111341239048225 0 1 8 9 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                        · exact Or.inr (fast10 141245713883920 1 3 2 6 7 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
                      · exact Or.inr (fast10 70740949891105 0 1 5 11 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e39 G with r4_9|b4_9
              · rcases e59 G with r9_11|b9_11
                · rcases e38 G with r4_8|b4_8
                  · rcases e45 G with r5_9|b5_9
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 130305018300705 0 1 8 4 5 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3805345581345 0 1 10 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167568154571265 0 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 149078319378945 0 2 3 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 5720903223585 0 1 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 140963669370145 0 1 9 8 2 3 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 6004368705825 0 1 4 5 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 141100003762960 1 3 2 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
                    · exact Or.inr (fast10 141174122755105 0 1 3 2 8 9 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 140761806287905 0 1 3 2 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 6893581382145 0 2 3 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · exact Or.inr (fast10 132377770734625 0 1 3 2 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 158766159311905 0 1 3 2 8 9 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
        · rcases e22 G with r2_6|b2_6
          · rcases e59 G with r9_11|b9_11
            · rcases e24 G with r2_8|b2_8
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 149065436562465 0 1 8 2 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 8350295458305 0 2 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 6893581382145 0 2 3 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 167127817672225 0 1 5 4 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 5721037408545 0 1 9 8 10 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                · exact Or.inr (fast10 158555705926945 0 1 9 8 2 3 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
            · rcases e24 G with r2_8|b2_8
              · rcases e6 G with r0_8|b0_8
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 8349490152225 0 1 2 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10110462543105 0 8 9 3 2 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 134142975361825 0 1 2 3 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 141400644800545 0 1 5 4 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 158912182769185 0 1 5 4 3 2 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_0 G b0_7))
          · exact Or.inr (fast10 150635898230305 0 1 5 4 3 2 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
end WildCycles.Offset
